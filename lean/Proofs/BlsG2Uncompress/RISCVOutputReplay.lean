import Proofs.BlsG2Uncompress.RISCVOutputCopy
import Proofs.BlsG2Uncompress.RISCVOneReplay

namespace Crypto.BlsG2Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (DataGrants observations public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop runCopy)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem output_setup_checked : checkFragment 0x1bc outputSetup = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem output_loop_checked : checkFragment 0x1c4 copyLoop = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem output_loop_paired {base : Addr} (s t : CPU)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 29#5, 30#5, 7#5] s t)
    (posS : ∀ n < 36, (runCopy s n).pc = base + 0x1c4#64)
    (posT : ∀ n < 36, (runCopy t n).pc = base + 0x1c4#64)
    (dataS : ∀ n < 36, DataGrants copyLoop (runCopy s n))
    (dataT : ∀ n < 36, DataGrants copyLoop (runCopy t n))
    (n : Nat) (fits : n ≤ 36) :
    Replay base s (copyEvents s n) (runCopy s n) ∧
      Replay base t (copyEvents s n) (runCopy t n) ∧
      PublicFlow [0#5, 29#5, 30#5, 7#5] (runCopy s n) (runCopy t n) := by
  induction n with
  | zero => exact ⟨.nil _, .nil _, same⟩
  | succ n ih =>
    have before : n ≤ 36 := by omega
    have count : n < 36 := by omega
    obtain ⟨frontS, frontT, flow⟩ := ih before
    obtain ⟨is, es⟩ := frontS.keeps_code imageS entryS
    obtain ⟨it, et⟩ := frontT.keeps_code imageT entryT
    have stepS := fragment_replay output_loop_checked (posS n count) is es (dataS n count)
    have stepT := fragment_replay output_loop_checked (posT n count) it et (dataT n count)
    have visible := public_fragment (ops := copyLoop) (selected := [0#5, 29#5, 30#5, 7#5])
      (by decide +kernel) flow
    rw [← visible.1] at stepT
    exact ⟨frontS.append stepS, frontT.append stepT, visible.2⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem output_copy_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x1bc#64) (pcT : t.pc = base + 0x1bc#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5, 18#5] s t)
    (posS : ∀ n < 36, (runCopy (execute outputSetup s) n).pc = base + 0x1c4#64)
    (posT : ∀ n < 36, (runCopy (execute outputSetup t) n).pc = base + 0x1c4#64)
    (dataS : ∀ n < 36, DataGrants copyLoop (runCopy (execute outputSetup s) n))
    (dataT : ∀ n < 36, DataGrants copyLoop (runCopy (execute outputSetup t) n)) :
    ∃ events, events.length ≤ 220 ∧ Replay base s events (runCopy (execute outputSetup s) 36) ∧
      Replay base t events (runCopy (execute outputSetup t) 36) := by
  have firstS := fragment_replay output_setup_checked pcS imageS entryS (DataGrants.no_memory outputSetup s (by decide +kernel))
  have firstT := fragment_replay output_setup_checked pcT imageT entryT (DataGrants.no_memory outputSetup t (by decide +kernel))
  have flow := public_fragment (ops := outputSetup) (selected := [0#5, 29#5, 30#5, 7#5]) (by decide +kernel) same
  rw [← flow.1] at firstT
  obtain ⟨is, es⟩ := firstS.keeps_code imageS entryS
  obtain ⟨it, et⟩ := firstT.keeps_code imageT entryT
  obtain ⟨loopS, loopT, _⟩ := output_loop_paired _ _ is it es et flow.2 posS posT dataS dataT 36 (by decide)
  exact ⟨observations outputSetup s ++ copyEvents (execute outputSetup s) 36, (by simp only [copyEvents, List.length_append, List.length_nil, Crypto.AES128CTR.RISCV64.observations_length]; decide), firstS.append loopS, firstT.append loopT⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem output_copy_positions (base : Addr) (s : CPU) (pc : s.pc = base + 0x1bc#64)
    (sourceValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5) 36).Valid)
    (destValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 18#5) 36).Valid)
    (separate : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 18#5) 36).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5) 36)) :
    (∀ n < 36, (runCopy (execute outputSetup s) n).pc = base + 0x1c4#64) ∧
      (runCopy (execute outputSetup s) 36).pc = base + 0x1d6#64 ∧
      (runCopy (execute outputSetup s) 36).reg 2#5 = s.reg 2#5 := by
  let ready := execute outputSetup s
  obtain ⟨src, dst, count, stack, mem⟩ := output_setup_effect s
  change ready.reg 29#5 = _ at src
  change ready.reg 30#5 = _ at dst
  change ready.reg 7#5 = _ at count
  change ready.reg 2#5 = _ at stack
  have destination : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.target ready) 36).Valid := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 30#5) 36).Valid
    rw [dst]; exact destValid
  have source : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.source ready) 36).Valid := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 29#5) 36).Valid
    rw [src]; exact sourceValid
  have apart : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.target ready) 36).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.source ready) 36) := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 30#5) 36).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 29#5) 36)
    rw [dst, src]; exact separate
  have readyPC : ready.pc = base + 0x1c4#64 := by
    have advance := Crypto.AES128CTR.RISCV64.linear_run_pc outputSetup s (by decide +kernel)
    simp (config := {decide := true}) [outputSetup, insn, Crypto.BlsFp6Mul.RISCV64.move,
      Crypto.AES128CTR.RISCV64.Op.width, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.width, Crypto.ChaCha20.RISCV64.Op.width,
      Crypto.HMACSHA256.RISCV64.Op.width, pc, BitVec.add_assoc] at advance ⊢
    exact advance
  constructor
  · intro n bound
    have effect := Crypto.BlsFp12Conjugate.RISCV64.copy_prefix_effect ready count destination source (Or.inr apart) n (by omega)
    rw [effect.pc, if_neg (by omega : n ≠ 36)]
    exact readyPC
  · have effect := Crypto.BlsFp12Conjugate.RISCV64.copy_prefix_effect ready count destination source (Or.inr apart) 36 (by decide)
    refine ⟨?_, effect.stack.trans stack⟩
    rw [effect.pc, if_pos rfl, readyPC, BitVec.add_assoc]
    rfl

set_option maxRecDepth 20000 in
theorem output_loop_grants (s : CPU)
    (sourceValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5) 36).Valid)
    (destValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 18#5) 36).Valid)
    (separate : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 18#5) 36).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5) 36))
    (readable : ∀ n < 36, (Crypto.RISCV64.Access.read
      (s.reg 2#5 + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true)
    (writable : ∀ n < 36, (Crypto.RISCV64.Access.write
      (s.reg 18#5 + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true) :
    ∀ n < 36, DataGrants copyLoop (runCopy (execute outputSetup s) n) := by
  intro n bound
  let ready := execute outputSetup s
  obtain ⟨src0, dst0, count, stack, memory⟩ := output_setup_effect s
  change ready.reg 29#5 = _ at src0
  change ready.reg 30#5 = _ at dst0
  change ready.reg 7#5 = _ at count
  change ready.mem = _ at memory
  have destination : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.target ready) 36).Valid := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 30#5) 36).Valid
    rw [dst0]; exact destValid
  have source : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.source ready) 36).Valid := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 29#5) 36).Valid
    rw [src0]; exact sourceValid
  have apart : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.target ready) 36).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.source ready) 36) := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 30#5) 36).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 29#5) 36)
    rw [dst0, src0]; exact separate
  have effect := Crypto.BlsFp12Conjugate.RISCV64.copy_prefix_effect ready count destination source (Or.inr apart) n (by omega)
  have src : (runCopy ready n).reg 29#5 = s.reg 2#5 + BitVec.ofNat 64 (8 * n) := by
    change Crypto.BlsFp12Conjugate.RISCV64.source (runCopy ready n) = _
    rw [effect.src]
    change ready.reg 29#5 + _ = _
    rw [src0]
  have dst : (runCopy ready n).reg 30#5 = s.reg 18#5 + BitVec.ofNat 64 (8 * n) := by
    change Crypto.BlsFp12Conjugate.RISCV64.target (runCopy ready n) = _
    rw [effect.dst]
    change ready.reg 30#5 + _ = _
    rw [dst0]
  apply one_loop_data
  · rw [src]
    apply copy_keeps_permitted
    rw [memory]
    exact readable n bound
  · rw [dst]
    apply copy_keeps_permitted
    rw [memory]
    exact writable n bound




#print axioms output_setup_checked
#print axioms output_loop_checked
#print axioms output_loop_paired
#print axioms output_copy_paired
#print axioms output_copy_positions
#print axioms output_loop_grants

end Crypto.BlsG2Uncompress.RISCV64
