import ForShor.Extensions.VE2.SparseJoin

namespace Shor.VE2.Native.ChunkProgram

def branch (c q t : ℕ) (body : NProg) : NProg :=
  (([NOp.and c q t true true] : NProg) ++ body) ++ [NOp.andAdj c q t true true]

def below (c : ℕ) (addr scratch R : List ℕ) (T : List Bool → ℕ) : NProg :=
  match addr with
  | [] => loadK c R (T [])
  | q :: qs =>
    let t := scratch.headD 0
    (([NOp.x q] : NProg) ++ branch c q t
      (below t qs scratch.tail R (fun bits => T (false :: bits)))) ++
    (([NOp.x q] : NProg) ++ branch c q t
      (below t qs scratch.tail R (fun bits => T (true :: bits))))
termination_by structural addr

def query (first : ℕ) (rest scratch R : List ℕ) (T : List Bool → ℕ) : NProg :=
  (([NOp.x first] : NProg) ++ below first rest scratch R (fun bits => T (false :: bits))) ++
  (([NOp.x first] : NProg) ++ below first rest scratch R (fun bits => T (true :: bits)))

end Shor.VE2.Native.ChunkProgram
