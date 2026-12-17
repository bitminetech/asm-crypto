import Proofs.BlsG2Uncompress.RISCVZStores
import Proofs.BlsG2Uncompress.RISCVSignReplay
import Proofs.BlsG2Uncompress.PointMemory

set_option maxRecDepth 24000
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy copyLoop)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsG2Double (readPoint)
open Crypto.AES128CTR.RISCV64 (runDecoded run_keeps_register)
open Crypto.RISCV64 (Reg)

def published (s : CPU) := runCopy (execute outputSetup s) 36
def compared (s : CPU) := execute signDecision (published s)

structure PublishAccess (s : CPU) : Prop where
  source : (copiedRegion (s.reg 2#5) 36).Valid
  dest : (copiedRegion (s.reg 18#5) 36).Valid
  apart : (copiedRegion (s.reg 18#5) 36).Disjoint (copiedRegion (s.reg 2#5) 36)
  read : ∀ n < 36, (Access.read (s.reg 2#5 + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true
  write : ∀ n < 36, (Access.write (s.reg 18#5 + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true
  flag : (Access.read (s.reg 2#5 + 384#64) .double).permitted s.mem = true

theorem PublishAccess.advance (h : PublishAccess s) (stable : Stable s t) (held : Anchored s t) :
    PublishAccess t := by
  constructor
  · rw [held.stack]; exact h.source
  · rw [held.output]; exact h.dest
  · rw [held.output, held.stack]; exact h.apart
  · rw [held.stack]; exact fun n hn => stable.keeps_access _ (h.read n hn)
  · rw [held.output]; exact fun n hn => stable.keeps_access _ (h.write n hn)
  · rw [held.stack]; exact stable.keeps_access _ h.flag

theorem published_register (s : CPU) (r : Reg) (kept : r ∈ ([9#5, 18#5, 19#5] : List Reg)) :
    (published s).reg r = s.reg r := by
  unfold published
  rw [copy_register _ _ _ kept]
  change (runDecoded outputSetup s).reg r = _
  apply run_keeps_register
  simp only [List.mem_cons, List.not_mem_nil, or_false] at kept
  rcases kept with rfl | rfl | rfl <;> decide +kernel

theorem PublishAccess.copy_effect (h : PublishAccess s) (pc : s.pc = base + 0x1bc#64) :
    (published s).pc = base + 0x1d6#64 ∧ Anchored s (published s) ∧
      readPoint (published s).mem (s.reg 18#5) = readPoint s.mem (s.reg 2#5) ∧
      ∀ p, ¬(copiedRegion (s.reg 18#5) 36).Contains p → (published s).mem.cells p = s.mem.cells p := by
  unfold published
  have pos := output_copy_positions base s pc h.source h.dest h.apart
  refine ⟨pos.2.1, ⟨pos.2.2, published_register s _ (by decide), published_register s _ (by decide),
    published_register s _ (by decide)⟩, ?_, output_outside s h.source h.dest h.apart⟩
  rw [(copied_output s h.source h.dest h.apart).1]
  exact copy_point_value s.mem (s.reg 18#5) (s.reg 2#5)

theorem publish_paired (left : PublishAccess s) (right : PublishAccess t)
    (pcS : s.pc = base + 0x1bc#64) (pcT : t.pc = base + 0x1bc#64)
    (hs : WrapperReady base s) (ht : WrapperReady base t)
    (sp : s.reg 2#5 = t.reg 2#5) (out : s.reg 18#5 = t.reg 18#5)
    (head : s.reg 19#5 = t.reg 19#5) :
    ∃ ev, ev.length ≤ 320 ∧ Replay base s ev (compared s) ∧ Replay base t ev (compared t) := by
  have flow : PublicFlow [0#5, 2#5, 18#5] s t := by
    refine ⟨pcS.trans pcT.symm, ?_⟩
    intro r hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact sp
    · exact out
  obtain ⟨_, n, x, y⟩ := output_copy_paired s t pcS pcT hs.image ht.image hs.grants ht.grants flow
    (output_copy_positions base s pcS left.source left.dest left.apart).1
    (output_copy_positions base t pcT right.source right.dest right.apart).1
    (output_loop_grants s left.source left.dest left.apart left.read left.write)
    (output_loop_grants t right.source right.dest right.apart right.read right.write)
  obtain ⟨a, sa, _⟩ := left.copy_effect pcS
  obtain ⟨b, sb, _⟩ := right.copy_effect pcT
  have common : PublicFlow [0#5, 2#5, 19#5] (published s) (published t) := by
    refine ⟨a.trans b.symm, ?_⟩
    intro r hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · rw [sa.stack, sb.stack, sp]
    · rw [sa.header, sb.header, head]
  have ha := hs.advance x.stable
  have hb := ht.advance y.stable
  obtain ⟨_, m, p, q⟩ := sign_paired (published s) (published t) a b common ha.image hb.image ha.grants hb.grants
    (left.advance x.stable sa).flag (right.advance y.stable sb).flag
  exact ⟨_, by rw [List.length_append]; exact Nat.add_le_add n m, x.append p, y.append q⟩

#print axioms PublishAccess.advance
#print axioms published_register
#print axioms PublishAccess.copy_effect
#print axioms publish_paired

end Crypto.BlsG2Uncompress.RISCV64
