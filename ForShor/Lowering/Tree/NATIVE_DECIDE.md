# `native_decide` audit for `ForShor.Lowering.Tree` 

Commit: branch `feat/lowering-tree` over ForShor `1c34d96`.

Verdict key: `outside-closure` = the use is in a module that no dependency of
`ForShor.Lowering.Tree` imports, so it can never enter `design_sound`;
`replaced` = rewritten with `decide +kernel` / `norm_num` / `simp` + `omega`,
statement byte-identical.

The gate `scripts/check_tree_axioms.py` recomputes the closure and fails on any
`native_decide` inside it, and on any axiom outside {propext, Classical.choice, Quot.sound}.

## Finding (differs from the plan's table)

The plan states 32 uses in `ShorVerification` and 6 more in `Extensions/VE2` and `Extensions/W1` that must be
replaced. At this commit the real tactic uses are:

| File | tactic uses | in the Tree closure? |
|---|---|---|
| `Emit/Tests/Core.lean` | 33 | no |
| `Emit/Tests/Genericity.lean` | 13 | no |
| `Emit/Tests/Qft.lean` | 6 | no |
| `Emit/Tests/ShorCircuit.lean` | 6 | no |
| `Emit/Tests/ShorGate.lean` | 2 | no |
| `Emit/Tests/TopChunk.lean` | 10 | no |
| `ShorVerification/Submission/Audit.lean` | 3 | no |
| `ShorVerification/Submission/Check.lean` | 2 | no |

* total: **75** tactic uses, **0** of them in the closure of `ForShor.Lowering.Tree`;
* `ShorVerification/**`: **5** (not 32) — `Submission/Audit.lean` 3 (two are the
  deliberate bad-axiom fixtures of the audit itself) and `Submission/Check.lean` 2;
* `Extensions/VE2/**` and `Extensions/W1/**`: **0**. Every `native_decide` string in
  those files is a doc comment asserting that the module has none
  (`VE2/Proofs/{Leaf,TCount,TreePeak}`, `VE2/Windowed/{DecoderSpec,WordAccuracyCert}`,
  `Extensions/W1/Lookup`). **No replacement work is needed for the windowing and lookup
  interfaces**; the 6 rows the plan asks to replace do not exist.
* the remaining uses are all in `Emit/Tests/**`, the evaluation-tier test modules,
  which no library target of this work imports.

## Rows

| # | file:line | source | verdict |
|---|---|---|---|
| 1 | `Emit/Tests/Core.lean:27` | `native_decide` | outside-closure |
| 2 | `Emit/Tests/Core.lean:32` | `native_decide` | outside-closure |
| 3 | `Emit/Tests/Core.lean:60` | `example : 0 < LowGate.gateCount shorGateCostModel k3Program.circuit := by native` | outside-closure |
| 4 | `Emit/Tests/Core.lean:68` | `native_decide` | outside-closure |
| 5 | `Emit/Tests/Core.lean:70` | `example : (smallJson.getObjVal? "resources").toOption.isSome := by native_decide` | outside-closure |
| 6 | `Emit/Tests/Core.lean:137` | `native_decide` | outside-closure |
| 7 | `Emit/Tests/Core.lean:143` | `native_decide` | outside-closure |
| 8 | `Emit/Tests/Core.lean:149` | `native_decide` | outside-closure |
| 9 | `Emit/Tests/Core.lean:159` | `native_decide` | outside-closure |
| 10 | `Emit/Tests/Core.lean:171` | `native_decide` | outside-closure |
| 11 | `Emit/Tests/Core.lean:177` | `native_decide` | outside-closure |
| 12 | `Emit/Tests/Core.lean:189` | `native_decide` | outside-closure |
| 13 | `Emit/Tests/Core.lean:206` | `native_decide` | outside-closure |
| 14 | `Emit/Tests/Core.lean:209` | `example : (buildPhases 2 8 1 8).toOption.map List.length = some (q 2) := by nati` | outside-closure |
| 15 | `Emit/Tests/Core.lean:210` | `example : (buildPhases 3 8 1 8).toOption.map List.length = some (q 3) := by nati` | outside-closure |
| 16 | `Emit/Tests/Core.lean:297` | `native_decide` | outside-closure |
| 17 | `Emit/Tests/Core.lean:331` | `example : IR.Doc.wellFormed r2_3_doc = true := by native_decide` | outside-closure |
| 18 | `Emit/Tests/Core.lean:336` | `native_decide` | outside-closure |
| 19 | `Emit/Tests/Core.lean:360` | `example : IR.Doc.wellFormed r2_2_doc = true := by native_decide` | outside-closure |
| 20 | `Emit/Tests/Core.lean:402` | `⟨by decide, by native_decide, by native_decide⟩` | outside-closure |
| 21 | `Emit/Tests/Core.lean:413` | `native_decide` | outside-closure |
| 22 | `Emit/Tests/Core.lean:423` | `⟨by native_decide, by native_decide, by native_decide⟩` | outside-closure |
| 23 | `Emit/Tests/Core.lean:435` | `native_decide` | outside-closure |
| 24 | `Emit/Tests/Core.lean:472` | `example : IR.Doc.wellFormed r2_4nc_doc = true := by native_decide` | outside-closure |
| 25 | `Emit/Tests/Core.lean:477` | `native_decide` | outside-closure |
| 26 | `Emit/Tests/Core.lean:538` | `x_reserve_sufficient := by native_decide` | outside-closure |
| 27 | `Emit/Tests/Core.lean:539` | `z_reserve_sufficient := by native_decide` | outside-closure |
| 28 | `Emit/Tests/Core.lean:553` | `native_decide` | outside-closure |
| 29 | `Emit/Tests/Core.lean:563` | `{ owned_disjoint := by native_decide` | outside-closure |
| 30 | `Emit/Tests/Core.lean:564` | `x_reserve_sufficient := by native_decide` | outside-closure |
| 31 | `Emit/Tests/Core.lean:565` | `z_reserve_sufficient := by native_decide` | outside-closure |
| 32 | `Emit/Tests/Core.lean:566` | `control_disjoint := by native_decide }` | outside-closure |
| 33 | `Emit/Tests/Core.lean:580` | `native_decide` | outside-closure |
| 34 | `Emit/Tests/Genericity.lean:32` | `example : IR.Doc.wellFormed r2_7pp3_doc = true := by native_decide` | outside-closure |
| 35 | `Emit/Tests/Genericity.lean:64` | `⟨by decide, by native_decide, by native_decide⟩` | outside-closure |
| 36 | `Emit/Tests/Genericity.lean:78` | `native_decide` | outside-closure |
| 37 | `Emit/Tests/Genericity.lean:111` | `consumes := by native_decide` | outside-closure |
| 38 | `Emit/Tests/Genericity.lean:112` | `returns := by native_decide }` | outside-closure |
| 39 | `Emit/Tests/Genericity.lean:119` | `example : IR.Doc.wellFormed r2_7c_doc = true := by native_decide` | outside-closure |
| 40 | `Emit/Tests/Genericity.lean:155` | `⟨by native_decide, by native_decide, by native_decide⟩` | outside-closure |
| 41 | `Emit/Tests/Genericity.lean:167` | `native_decide` | outside-closure |
| 42 | `Emit/Tests/Genericity.lean:180` | `example : IR.Doc.wellFormed r2_7q3_doc = true := by native_decide` | outside-closure |
| 43 | `Emit/Tests/Genericity.lean:214` | `theorem r2_7q3_hworkspace : QFTReserveOK r2_7q3_ops r2_7q3_r := ⟨by native_decid` | outside-closure |
| 44 | `Emit/Tests/Genericity.lean:228` | `native_decide` | outside-closure |
| 45 | `Emit/Tests/Genericity.lean:269` | `theorem r2_7cq_hworkspace : QFTReserveOK r2_7c_ops r2_7cq_r := ⟨by native_decide` | outside-closure |
| 46 | `Emit/Tests/Genericity.lean:282` | `native_decide` | outside-closure |
| 47 | `Emit/Tests/Qft.lean:66` | `theorem r2_5w4_hworkspace : QFTReserveOK r2_5_ops r2_5w4_r := ⟨by native_decide⟩` | outside-closure |
| 48 | `Emit/Tests/Qft.lean:80` | `native_decide` | outside-closure |
| 49 | `Emit/Tests/Qft.lean:87` | `theorem r2_5w8_hworkspace : QFTReserveOK r2_5_ops r2_5w8_r := ⟨by native_decide⟩` | outside-closure |
| 50 | `Emit/Tests/Qft.lean:101` | `native_decide` | outside-closure |
| 51 | `Emit/Tests/Qft.lean:145` | `native_decide` | outside-closure |
| 52 | `Emit/Tests/Qft.lean:149` | `example : t41_oracle "nextWidth" [t41_wMax + 1, t41_wMax + 1] = none := by nativ` | outside-closure |
| 53 | `Emit/Tests/ShorCircuit.lean:74` | `example : IR.Doc.wellFormed r2_6_doc = true := by native_decide` | outside-closure |
| 54 | `Emit/Tests/ShorCircuit.lean:85` | `native_decide` | outside-closure |
| 55 | `Emit/Tests/ShorCircuit.lean:126` | `native_decide` | outside-closure |
| 56 | `Emit/Tests/ShorCircuit.lean:130` | `native_decide` | outside-closure |
| 57 | `Emit/Tests/ShorCircuit.lean:138` | `native_decide` | outside-closure |
| 58 | `Emit/Tests/ShorCircuit.lean:163` | `native_decide` | outside-closure |
| 59 | `Emit/Tests/ShorGate.lean:76` | `example : IR.Doc.wellFormed r2_6g_doc = true := by native_decide` | outside-closure |
| 60 | `Emit/Tests/ShorGate.lean:87` | `native_decide` | outside-closure |
| 61 | `Emit/Tests/TopChunk.lean:70` | `good := goodToomCookPoints_of_distinct rfl (by native_decide)` | outside-closure |
| 62 | `Emit/Tests/TopChunk.lean:72` | `consumes := by native_decide` | outside-closure |
| 63 | `Emit/Tests/TopChunk.lean:73` | `returns := by native_decide }` | outside-closure |
| 64 | `Emit/Tests/TopChunk.lean:78` | `example : IR.Doc.wellFormed t11a_doc = true := by native_decide` | outside-closure |
| 65 | `Emit/Tests/TopChunk.lean:91` | `native_decide` | outside-closure |
| 66 | `Emit/Tests/TopChunk.lean:121` | `good := goodToomCookPoints_of_distinct rfl (by native_decide)` | outside-closure |
| 67 | `Emit/Tests/TopChunk.lean:123` | `consumes := by native_decide` | outside-closure |
| 68 | `Emit/Tests/TopChunk.lean:124` | `returns := by native_decide }` | outside-closure |
| 69 | `Emit/Tests/TopChunk.lean:129` | `example : IR.Doc.wellFormed t11b_doc = true := by native_decide` | outside-closure |
| 70 | `Emit/Tests/TopChunk.lean:145` | `native_decide` | outside-closure |
| 71 | `ShorVerification/Submission/Audit.lean:125` | `theorem native_bad : (2 : Nat) + 2 = 4 := by native_decide` | outside-closure |
| 72 | `ShorVerification/Submission/Audit.lean:174` | `example : substituted = [9, 9, 9] := by native_decide` | outside-closure |
| 73 | `ShorVerification/Submission/Audit.lean:187` | `theorem target : (2 : Nat) + 2 = 4 := by native_decide` | outside-closure |
| 74 | `ShorVerification/Submission/Check.lean:95` | `example : _root_.Shor.IR.Doc.wellFormed doc = true := by native_decide` | outside-closure |
| 75 | `ShorVerification/Submission/Check.lean:102` | `example : _root_.Shor.Reflect.submissionChecks setup doc = true := by native_dec` | outside-closure |
