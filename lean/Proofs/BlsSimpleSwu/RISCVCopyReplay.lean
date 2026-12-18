import Proofs.BlsSimpleSwu.RISCVCopyData

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.AES128CTR.RISCV64 (DataGrants observations public_fragment observations_length)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def copyRegs (point : Bool) : List Reg := [0, if point then 10 else 29, 30, 7]

theorem setup_checked (point : Bool) : checkFragment (setupOffset point) (setup point) = true := by
  cases point
  · exact copyXSetup_checked
  · exact copyPointSetup_checked

theorem body_checked (point : Bool) : checkFragment (bodyOffset point) (body point) = true := by
  cases point
  · exact copyXBody_checked
  · exact copyPointBody_checked

def copyEvents (point : Bool) (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n + 1 => copyEvents point s n ++ observations (body point) (runCopy point s n)

theorem copy_length (point : Bool) (s : CPU) (n : Nat) : (copyEvents point s n).length = 6 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copyEvents, List.length_append, ih, observations_length, body_shape, Nat.mul_succ]
    rfl

theorem CopyAccess.position {base : Addr} {point : Bool} {s : CPU} (h : CopyAccess point s)
    (pc : s.pc = base + BitVec.ofNat 64 (setupOffset point)) (n : Nat) (bound : n < words point) :
    (runCopy point (copyStart point s) n).pc = base + BitVec.ofNat 64 (bodyOffset point) := by
  rw [(h.progress n (by omega)).pc, if_neg (by omega), (copy_init point s).pc, pc, BitVec.add_assoc]
  cases point <;> rfl

theorem copy_loop_paired {base : Addr} (point : Bool) (s t : CPU)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow (copyRegs point) s t)
    (posS : ∀ n < words point, (runCopy point s n).pc = base + BitVec.ofNat 64 (bodyOffset point))
    (posT : ∀ n < words point, (runCopy point t n).pc = base + BitVec.ofNat 64 (bodyOffset point))
    (dataS : ∀ n < words point, DataGrants (body point) (runCopy point s n))
    (dataT : ∀ n < words point, DataGrants (body point) (runCopy point t n))
    (n : Nat) (fits : n ≤ words point) :
    Replay base s (copyEvents point s n) (runCopy point s n) ∧
      Replay base t (copyEvents point s n) (runCopy point t n) ∧
      PublicFlow (copyRegs point) (runCopy point s n) (runCopy point t n) := by
  induction n with
  | zero => exact ⟨.nil _, .nil _, same⟩
  | succ n ih =>
    have before : n ≤ words point := by omega
    have count : n < words point := by omega
    obtain ⟨frontS, frontT, flow⟩ := ih before
    obtain ⟨is, es⟩ := frontS.keeps_code imageS entryS
    obtain ⟨it, et⟩ := frontT.keeps_code imageT entryT
    have stepS := fragment_replay (body_checked point) (posS n count) is es (dataS n count)
    have stepT := fragment_replay (body_checked point) (posT n count) it et (dataT n count)
    have visible := public_fragment (ops := (body point)) (selected := (copyRegs point))
      (by cases point <;> decide +kernel) flow
    rw [← visible.1] at stepT
    exact ⟨frontS.append stepS, frontT.append stepT, visible.2⟩

theorem copy_paired {base : Addr} (point : Bool) (s t : CPU)
    (pcS : s.pc = base + BitVec.ofNat 64 (setupOffset point))
    (pcT : t.pc = base + BitVec.ofNat 64 (setupOffset point))
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (stack : s.reg 2#5 = t.reg 2#5) (output : s.reg 9#5 = t.reg 9#5)
    (dataS : CopyAccess point s) (dataT : CopyAccess point t) :
    ∃ events, events.length = 3 + 6 * words point ∧ Replay base s events (copied point s) ∧
      Replay base t events (copied point t) := by
  have free (u : CPU) : DataGrants (setup point) u := by
    apply DataGrants.no_memory
    cases point <;> decide +kernel
  have firstS := fragment_replay (setup_checked point) pcS imageS entryS (free s)
  have firstT := fragment_replay (setup_checked point) pcT imageT entryT (free t)
  have same : PublicFlow [0#5, 2#5, 9#5] s t := by
    refine ⟨pcS.trans pcT.symm, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rfl
    · exact stack
    · exact output
  have flow := public_fragment (ops := setup point) (selected := copyRegs point)
    (by cases point <;> decide +kernel) same
  rw [← flow.1] at firstT
  obtain ⟨is, es⟩ := firstS.keeps_code imageS entryS
  obtain ⟨it, et⟩ := firstT.keeps_code imageT entryT
  obtain ⟨ls, lt, _⟩ := copy_loop_paired point _ _ is it es et flow.2
    (dataS.position pcS) (dataT.position pcT) dataS.data dataT.data (words point) (Nat.le_refl _)
  refine ⟨observations (setup point) s ++ copyEvents point (copyStart point s) (words point), ?_,
    firstS.append ls, firstT.append lt⟩
  rw [List.length_append, observations_length, copy_length]
  cases point <;> rfl

#print axioms setup_checked
#print axioms body_checked
#print axioms copy_length
#print axioms CopyAccess.position
#print axioms copy_loop_paired
#print axioms copy_paired

end Crypto.BlsSimpleSwu.RISCV64
