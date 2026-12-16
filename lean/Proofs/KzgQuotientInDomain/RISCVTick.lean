import Proofs.KzgQuotientInDomain.RISCVTickTrace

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

variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}
variable {b : Bool} {es : List (List Access)}

structure Ticked (c : Context) (s t : CPU) (i : Nat) (b : Bool) (es : List (List Access)) : Prop where
  path : c.Path s es t
  stable : Outside c.frame.area (view s) (view t)
  after : AtIndex c t (i+1) (destination b i)


theorem tick_checked (h : AtIndex c s i (tickAt b)) (hi : i < 4096) :
    Ticked c s (tick b s) i b (tickEvents b s) := by
  have run := h.running
  have r := run.regs
  have path := tick_path h
  have mem : (tick b s).mem = s.mem := by
    cases b <;> simp only [tick,tickCode,Bool.false_eq_true,if_false,if_true,next_effect,advance_effect] <;> rfl
  have active := run.active.same path mem
  have saved : Registers c.entry (tick b s) := by
    cases b <;> simp only [tick,tickCode,Bool.false_eq_true,if_false,if_true,next_effect,advance_effect]
    all_goals constructor <;> simp (config := {decide := true}) [CPU.advance,CPU.put,CPU.reg,Vector.getElem_set]
    all_goals first | exact r.stack | exact r.dest | exact r.point | exact r.poly | exact r.value | exact r.roots | exact r.factors | exact r.inverse
  refine ⟨path,fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) mem,
    ⟨⟨active,saved⟩,?_,?_⟩⟩
  · cases b <;> simp only [tick,tickCode,Bool.false_eq_true,if_false,if_true,next_effect,
      advance_effect,h.indexEq,destination,tick_test hi]
    all_goals split
    all_goals simp only [CPU.advance,CPU.put,h.pc,BitVec.add_assoc]
    all_goals rfl
  · cases b <;> simp only [tick,tickCode,Bool.false_eq_true,if_false,if_true,next_effect,
      advance_effect,h.indexEq,BitVec.ofNat_add] <;> simp [CPU.advance,CPU.put,CPU.reg,Vector.getElem_set]

theorem tick_pair (h : AtIndex c s i (tickAt b)) (g : AtIndex d t i (tickAt b)) (same : Public c d)
    (hi : i < 4096) :
    ∃ u v es, Ticked c s u i b es ∧ Ticked d t v i b es ∧ es.length ≤ 5 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  obtain ⟨e,n⟩ := tick_public b pc
  exact ⟨_,_,_,tick_checked h hi,by rw [e];exact tick_checked g hi,n⟩

end Crypto.Kzg.QuotientInDomain.RISCV64
