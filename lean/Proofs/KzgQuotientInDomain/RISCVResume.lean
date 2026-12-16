import Proofs.KzgQuotientInDomain.Reset
import Proofs.KzgQuotientInDomain.RISCVResetTrace

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}
variable {es : List (List Access)}

structure ResetRun (c : Context) (s t : CPU) (es : List (List Access)) : Prop where
  path : c.Path s es t
  after : AtIndex c t 0 (startPC .diff)
  clear : Reset c.req c.frame (view s) (view t)

theorem reset_run (h : Running c s) (p : s.pc = link c.base .batch) :
    ResetRun c s (reset s) (clearEvents s) := by
  have path := reset_path h p
  have r := h.regs
  have l := h.active.ready.layout
  have state : reset s = {(s.put 24#5 0) with pc := s.pc + 18#64, mem := writeWords s.mem (s.reg 9#5) (fun _ => 0) 4} := clear_effect s
  have mem : view (reset s) = writeWords (view s) c.req.result (fun _ => 0) 4 := by
    rw [state]
    exact congrArg (fun q => writeWords (view s) q (fun _ => 0) 4) r.dest
  have stored := Reset.make l (Preserved.same mem)
    (fun q _ => congrArg (fun m : Arm64.Memory => m.cells q) mem)
  have saved : Registers c.entry (reset s) := by
    rw [state]
    constructor <;> simp (config := {decide := true}) [CPU.put,CPU.reg,Vector.getElem_set]
    all_goals first | exact r.stack | exact r.dest | exact r.point | exact r.poly | exact r.value |
      exact r.roots | exact r.factors | exact r.inverse
  refine ⟨path,⟨⟨h.active.step path stored.stable,saved⟩,?_,?_⟩,stored⟩
  · rw [state]
    change s.pc + 18#64 = _
    rw [p,link,BitVec.add_assoc];rfl
  · rw [state]
    simp [CPU.reg,CPU.put,Vector.getElem_set]

theorem reset_pair (h : Running c s) (g : Running d t) (same : Public c d)
    (a : s.pc = link c.base .batch) (b : t.pc = link d.base .batch) :
    ∃ u v es, ResetRun c s u es ∧ ResetRun d t v es ∧ es.length ≤ 6 := by
  obtain ⟨e,n⟩ := reset_trace h g same (by rw [a,b,same.base])
  exact ⟨_,_,_,reset_run h a,by rw [e];exact reset_run g b,n⟩

end Crypto.Kzg.QuotientInDomain.RISCV64
