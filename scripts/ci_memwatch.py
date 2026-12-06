#!/usr/bin/env python3
"""Measurement only: record memory every few seconds for the whole CI job.

CI has never recorded memory (audit FC-14), so nobody knows how much headroom
the 16 GB runner has beside the 9-12 GB exact evaluations, which is what decides
whether any post-build step may overlap another. This changes nothing a step
does: it is started once, in the background, and only reads /proc and `ps`.

  ci_memwatch.py --out memwatch.tsv [--interval 5] [--max-seconds 10800]
  ci_memwatch.py --summarize memwatch.tsv

One row per sample: epoch, MemTotal, MemAvailable, AnonPages, SwapFree (kB),
the number of `lean` processes, the three largest processes (comm:rss_kB) and the
arguments of the running `lake` command. AnonPages, not the sum of RSS, is the
figure that matters: Lean maps .olean files, which RSS counts per process but
which the kernel can drop, so summed RSS overcounts concurrent `lean` processes.
Used with the job's step timestamps (or the `lake` column), it gives the peak per
step.
"""
import os
import subprocess
import sys
import time

COLUMNS = ("epoch", "mem_total_kb", "mem_available_kb", "anon_pages_kb",
           "swap_free_kb", "lean_procs", "top1", "top2", "top3", "lake_args")


def parse_meminfo(text):
    """{'MemTotal': kB, ...} from the text of /proc/meminfo."""
    out = {}
    for line in text.splitlines():
        key, _, rest = line.partition(":")
        fields = rest.split()
        if fields and fields[0].isdigit():
            out[key.strip()] = int(fields[0])
    return out


def parse_ps(text):
    """Rows (rss_kb, comm, args) from `ps -eo rss=,comm=,args=`."""
    rows = []
    for line in text.splitlines():
        parts = line.split(None, 2)
        if len(parts) >= 2 and parts[0].isdigit():
            rows.append((int(parts[0]), parts[1], parts[2] if len(parts) > 2 else ""))
    return rows


def lake_args(rows):
    """Arguments of the first `lake` process after the word `lake`, else ''."""
    for _, comm, args in rows:
        if comm == "lake":
            return " ".join(args.split()[1:])[:100]
    return ""


def sample(meminfo_text, ps_text, now=None):
    mi = parse_meminfo(meminfo_text)
    rows = parse_ps(ps_text)
    top = sorted(rows, key=lambda r: -r[0])[:3]
    tops = [f"{c}:{r}" for r, c, _ in top] + [""] * (3 - len(top))
    return [
        f"{int(time.time() if now is None else now)}",
        str(mi.get("MemTotal", "")), str(mi.get("MemAvailable", "")),
        str(mi.get("AnonPages", "")), str(mi.get("SwapFree", "")),
        str(sum(1 for _, c, _ in rows if c == "lean")),
        tops[0], tops[1], tops[2], lake_args(rows),
    ]


def read_ps():
    return subprocess.run(["ps", "-eo", "rss=,comm=,args="], capture_output=True,
                          text=True, check=False).stdout


def watch(out_path, interval, max_seconds, meminfo_path="/proc/meminfo"):
    deadline = time.time() + max_seconds
    with open(out_path, "a", buffering=1) as f:
        if f.tell() == 0:
            f.write("\t".join(COLUMNS) + "\n")
        while time.time() < deadline:
            try:
                with open(meminfo_path) as m:
                    row = sample(m.read(), read_ps())
                f.write("\t".join(row) + "\n")
            except OSError:
                pass  # a missed sample is not an error
            time.sleep(interval)


def summarize(path):
    """Per `lake` command: samples, peak AnonPages, minimum MemAvailable, peak lean count."""
    groups = {}
    with open(path) as f:
        next(f, None)
        for line in f:
            c = line.rstrip("\n").split("\t")
            if len(c) < len(COLUMNS) or not c[2].isdigit() or not c[3].isdigit():
                continue
            g = groups.setdefault(c[9] or "(no lake running)",
                                  {"n": 0, "anon": 0, "avail": 10**12, "lean": 0, "total": 0})
            g["n"] += 1
            g["anon"] = max(g["anon"], int(c[3]))
            g["avail"] = min(g["avail"], int(c[2]))
            g["lean"] = max(g["lean"], int(c[5] or 0))
            g["total"] = int(c[1] or 0)
    lines = []
    for key, g in groups.items():
        lines.append(f"MEMWATCH lake [{key}] samples={g['n']} peak_anon_mb={g['anon'] // 1024} "
                     f"min_available_mb={g['avail'] // 1024} total_mb={g['total'] // 1024} "
                     f"max_lean_procs={g['lean']}")
    return lines


def main(argv):
    if "--summarize" in argv:
        for line in summarize(argv[argv.index("--summarize") + 1]):
            print(line)
        return 0
    arg = lambda name, default: argv[argv.index(name) + 1] if name in argv else default
    watch(arg("--out", "memwatch.tsv"), float(arg("--interval", "5")),
          float(arg("--max-seconds", "10800")))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
