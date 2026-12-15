import Proofs.KzgBatchInverse.X86Gates

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)



theorem jump_checked (adx : Bool) : checkFragment adx 390 backJump = true := by
  cases adx <;> decide +kernel

variable {c d : Context} {s t : Cpu} {i : Nat}

theorem Cursor.increment_public (h : Cursor c i 197 s) (g : Cursor d i 197 t) (same : Public c d) :
    parentTrace forwardStep s = parentTrace forwardStep t ∧ (parentTrace forwardStep s).length ≤ 2 := by
  have pc : s.rip = t.rip := by rw [h.pc,g.pc,same.base]
  rw [step_bytes.1]
  simp only [parentTrace,Crypto.Poly1305.X86_64.step_add_operand _ .r13 (.imm 1#64) 4 h.live (by decide),
    Crypto.Poly1305.X86_64.step_add_operand _ .r13 (.imm 1#64) 4 g.live (by decide),pc]
  exact ⟨rfl,Nat.le_refl _⟩

theorem Cursor.increment (h : Cursor c i 197 s) :
    Passed c (i+1) 67 s (execute forwardStep s) (parentTrace forwardStep s) := by
  have target : canonical (s.rip - 130#64) = true := by
    rw [h.pc,show c.base + BitVec.ofNat 64 197 - 130#64 = c.base + BitVec.ofNat 64 67 by bv_omega]
    exact h.ready.canonical_at _ (by decide)
  have effect := step_effect s h.live target
  have path : c.Path s (parentTrace forwardStep s) (execute forwardStep s) :=
    .main (fragment_replay ((fragments c.adx).forwardStepOK) h.pc h.ready.code h.ready.rights
      (by rw [step_bytes.1];exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩) effect.2.2.2)
  have mem := congrArg byteView effect.2.2.1
  refine ⟨path,⟨?_,h.active.same path mem,?_⟩,mem⟩
  · refine ⟨effect.2.2.2,?_,?_,?_,?_,?_⟩
    all_goals simp (config := {decide := true}) [effect.1,h.stack,h.source,h.dest,h.count,h.index,BitVec.ofNat_add]
  · rw [effect.2.1,h.pc];bv_omega

theorem Cursor.repeatBack_public (h : Cursor c i 390 s) (g : Cursor d i 390 t) (same : Public c d) :
    parentTrace backJump s = parentTrace backJump t ∧ (parentTrace backJump s).length ≤ 2 := by
  have pc : s.rip = t.rip := by rw [h.pc,g.pc,same.base]
  rw [step_bytes.2.1]
  simp only [parentTrace,pc]
  exact ⟨rfl, Nat.le_succ _⟩

theorem Cursor.repeatBack (h : Cursor c i 390 s) :
    Passed c i 220 s (execute backJump s) (parentTrace backJump s) := by
  have target : canonical (s.rip - 170#64) = true := by
    rw [h.pc,show c.base + BitVec.ofNat 64 390 - 170#64 = c.base + BitVec.ofNat 64 220 by bv_omega]
    exact h.ready.canonical_at _ (by decide)
  have effect := back_jump s h.live target
  have path : c.Path s (parentTrace backJump s) (execute backJump s) :=
    .main (fragment_replay (jump_checked c.adx) h.pc h.ready.code h.ready.rights
      (by rw [step_bytes.2.1];exact ⟨⟨[],rfl,by simp⟩,trivial⟩) (by rw [effect];exact h.live))
  have eq : (execute backJump s).mem = s.mem := by rw [effect]
  have mem := congrArg byteView eq
  refine ⟨path,⟨?_,h.active.same path mem,?_⟩,mem⟩
  · rw [effect]
    exact ⟨h.live,h.stack,h.dest,h.source,h.count,h.index⟩
  · rw [effect];change s.rip - 170#64 = _;rw [h.pc];bv_omega

end Crypto.Kzg.BatchInverse.X86_64
