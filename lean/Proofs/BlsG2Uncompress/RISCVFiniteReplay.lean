import Proofs.BlsG2Uncompress.RISCVOneReplay
import Proofs.BlsG2Uncompress.RISCVFiniteInput

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (DataGrants observations public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop runCopy)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem finite_setup_checked : checkFragment 0x118 copySetup = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem finite_loop_checked : checkFragment 0x120 copyLoop = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem finite_mask_checked : checkFragment 0x132 clearFlags = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem finite_loop_paired {base : Addr} (s t : CPU)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 29#5, 30#5, 7#5] s t)
    (posS : ∀ n < 12, (runCopy s n).pc = base + 0x120#64)
    (posT : ∀ n < 12, (runCopy t n).pc = base + 0x120#64)
    (dataS : ∀ n < 12, DataGrants copyLoop (runCopy s n))
    (dataT : ∀ n < 12, DataGrants copyLoop (runCopy t n))
    (n : Nat) (fits : n ≤ 12) :
    Replay base s (copyEvents s n) (runCopy s n) ∧
      Replay base t (copyEvents s n) (runCopy t n) ∧
      PublicFlow [0#5, 29#5, 30#5, 7#5] (runCopy s n) (runCopy t n) := by
  induction n with
  | zero => exact ⟨.nil _, .nil _, same⟩
  | succ n ih =>
    have before : n ≤ 12 := by omega
    have count : n < 12 := by omega
    obtain ⟨frontS, frontT, flow⟩ := ih before
    obtain ⟨is, es⟩ := frontS.keeps_code imageS entryS
    obtain ⟨it, et⟩ := frontT.keeps_code imageT entryT
    have stepS := fragment_replay finite_loop_checked (posS n count) is es (dataS n count)
    have stepT := fragment_replay finite_loop_checked (posT n count) it et (dataT n count)
    have visible := public_fragment (ops := copyLoop) (selected := [0#5, 29#5, 30#5, 7#5])
      (by decide +kernel) flow
    rw [← visible.1] at stepT
    exact ⟨frontS.append stepS, frontT.append stepT, visible.2⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem finite_copy_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x118#64) (pcT : t.pc = base + 0x118#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5, 9#5] s t)
    (posS : ∀ n < 12, (runCopy (execute copySetup s) n).pc = base + 0x120#64)
    (posT : ∀ n < 12, (runCopy (execute copySetup t) n).pc = base + 0x120#64)
    (dataS : ∀ n < 12, DataGrants copyLoop (runCopy (execute copySetup s) n))
    (dataT : ∀ n < 12, DataGrants copyLoop (runCopy (execute copySetup t) n)) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events (runCopy (execute copySetup s) 12) ∧
      Replay base t events (runCopy (execute copySetup t) 12) := by
  have firstS := fragment_replay finite_setup_checked pcS imageS entryS (DataGrants.no_memory copySetup s (by decide +kernel))
  have firstT := fragment_replay finite_setup_checked pcT imageT entryT (DataGrants.no_memory copySetup t (by decide +kernel))
  have flow := public_fragment (ops := copySetup) (selected := [0#5, 29#5, 30#5, 7#5]) (by decide +kernel) same
  rw [← flow.1] at firstT
  obtain ⟨is, es⟩ := firstS.keeps_code imageS entryS
  obtain ⟨it, et⟩ := firstT.keeps_code imageT entryT
  obtain ⟨loopS, loopT, _⟩ := finite_loop_paired _ _ is it es et flow.2 posS posT dataS dataT 12 (by decide)
  exact ⟨observations copySetup s ++ copyEvents (execute copySetup s) 12, (by simp only [copyEvents, List.length_append, List.length_nil, Crypto.AES128CTR.RISCV64.observations_length]; decide), firstS.append loopS, firstT.append loopT⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem finite_mask_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x132#64) (pcT : t.pc = base + 0x132#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5] s t)
    (dataS : DataGrants clearFlags s) (dataT : DataGrants clearFlags t) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events (execute clearFlags s) ∧ Replay base t events (execute clearFlags t) := by
  have firstS := fragment_replay finite_mask_checked pcS imageS entryS dataS
  have firstT := fragment_replay finite_mask_checked pcT imageT entryT dataT
  have flow := public_fragment (ops := clearFlags) (selected := []) (by decide +kernel) same
  rw [← flow.1] at firstT
  exact ⟨_, (by rw [Crypto.AES128CTR.RISCV64.observations_length]; decide), firstS, firstT⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem finite_prepare_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x118#64) (pcT : t.pc = base + 0x118#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5, 9#5] s t)
    (posS : ∀ n < 12, (runCopy (execute copySetup s) n).pc = base + 0x120#64)
    (posT : ∀ n < 12, (runCopy (execute copySetup t) n).pc = base + 0x120#64)
    (dataS : ∀ n < 12, DataGrants copyLoop (runCopy (execute copySetup s) n))
    (dataT : ∀ n < 12, DataGrants copyLoop (runCopy (execute copySetup t) n))
    (endS : (runCopy (execute copySetup s) 12).pc = base + 0x132#64)
    (endT : (runCopy (execute copySetup t) 12).pc = base + 0x132#64)
    (endFlow : PublicFlow [0#5, 2#5] (runCopy (execute copySetup s) 12) (runCopy (execute copySetup t) 12))
    (maskS : DataGrants clearFlags (runCopy (execute copySetup s) 12))
    (maskT : DataGrants clearFlags (runCopy (execute copySetup t) 12)) :
    ∃ events, events.length ≤ 200 ∧ Replay base s events (execute clearFlags (runCopy (execute copySetup s) 12)) ∧
      Replay base t events (execute clearFlags (runCopy (execute copySetup t) 12)) := by
  obtain ⟨a, aLen, frontS, frontT⟩ := finite_copy_paired s t pcS pcT imageS imageT entryS entryT same posS posT dataS dataT
  obtain ⟨is, es⟩ := frontS.keeps_code imageS entryS
  obtain ⟨it, et⟩ := frontT.keeps_code imageT entryT
  obtain ⟨b, bLen, backS, backT⟩ := finite_mask_paired _ _ endS endT is it es et endFlow maskS maskT
  exact ⟨a ++ b, (by simp only [List.length_append]; omega), frontS.append backS, frontT.append backT⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem finite_copy_positions (base : Addr) (s : CPU) (pc : s.pc = base + 0x118#64)
    (sourceValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 9#5) 12).Valid)
    (destValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 288#64) 12).Valid)
    (separate : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 288#64) 12).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 9#5) 12)) :
    (∀ n < 12, (runCopy (execute copySetup s) n).pc = base + 0x120#64) ∧
      (runCopy (execute copySetup s) 12).pc = base + 0x132#64 ∧
      (runCopy (execute copySetup s) 12).reg 2#5 = s.reg 2#5 := by
  let ready := execute copySetup s
  obtain ⟨src, dst, count, stack, mem⟩ := copy_setup_effect s
  change ready.reg 29#5 = _ at src
  change ready.reg 30#5 = _ at dst
  change ready.reg 7#5 = _ at count
  change ready.reg 2#5 = _ at stack
  have destination : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.target ready) 12).Valid := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 30#5) 12).Valid
    rw [dst]; exact destValid
  have source : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.source ready) 12).Valid := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 29#5) 12).Valid
    rw [src]; exact sourceValid
  have apart : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.target ready) 12).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.source ready) 12) := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 30#5) 12).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 29#5) 12)
    rw [dst, src]; exact separate
  have readyPC : ready.pc = base + 0x120#64 := by
    have advance := Crypto.AES128CTR.RISCV64.linear_run_pc copySetup s (by decide +kernel)
    simp (config := {decide := true}) [copySetup, insn, Crypto.BlsFp6Mul.RISCV64.move,
      Crypto.AES128CTR.RISCV64.Op.width, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.width, Crypto.ChaCha20.RISCV64.Op.width,
      Crypto.HMACSHA256.RISCV64.Op.width, pc, BitVec.add_assoc] at advance ⊢
    exact advance
  constructor
  · intro n bound
    have effect := copy_twelve ready count destination source (Or.inr apart) n (by omega)
    rw [effect.pc, if_neg (by omega : n ≠ 12)]
    exact readyPC
  · have effect := copy_twelve ready count destination source (Or.inr apart) 12 (by decide)
    refine ⟨?_, effect.stack.trans stack⟩
    rw [effect.pc, if_pos rfl, readyPC, BitVec.add_assoc]
    rfl

set_option maxRecDepth 20000 in
theorem finite_loop_grants (s : CPU)
    (sourceValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 9#5) 12).Valid)
    (destValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 288#64) 12).Valid)
    (separate : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 288#64) 12).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 9#5) 12))
    (readable : ∀ n < 12, (Crypto.RISCV64.Access.read
      (s.reg 9#5 + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true)
    (writable : ∀ n < 12, (Crypto.RISCV64.Access.write
      (s.reg 2#5 + 288#64 + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true) :
    ∀ n < 12, DataGrants copyLoop (runCopy (execute copySetup s) n) := by
  intro n bound
  let ready := execute copySetup s
  obtain ⟨src0, dst0, count, stack, memory⟩ := copy_setup_effect s
  change ready.reg 29#5 = _ at src0
  change ready.reg 30#5 = _ at dst0
  change ready.reg 7#5 = _ at count
  change ready.mem = _ at memory
  have destination : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.target ready) 12).Valid := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 30#5) 12).Valid
    rw [dst0]; exact destValid
  have source : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.source ready) 12).Valid := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 29#5) 12).Valid
    rw [src0]; exact sourceValid
  have apart : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.target ready) 12).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.source ready) 12) := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 30#5) 12).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 29#5) 12)
    rw [dst0, src0]; exact separate
  have effect := copy_twelve ready count destination source (Or.inr apart) n (by omega)
  have src : (runCopy ready n).reg 29#5 = s.reg 9#5 + BitVec.ofNat 64 (8 * n) := by
    change Crypto.BlsFp12Conjugate.RISCV64.source (runCopy ready n) = _
    rw [effect.src]
    change ready.reg 29#5 + _ = _
    rw [src0]
  have dst : (runCopy ready n).reg 30#5 = s.reg 2#5 + 288#64 + BitVec.ofNat 64 (8 * n) := by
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


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem finite_mask_grants (s : CPU)
    (readable : (Crypto.RISCV64.Access.read (s.reg 2#5 + 288#64) .byte).permitted s.mem = true)
    (writable : (Crypto.RISCV64.Access.write (s.reg 2#5 + 288#64) .byte).permitted s.mem = true) :
    DataGrants clearFlags s := by
  simpa (config := {decide := true}) [DataGrants, clearFlags, insn, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.pc_advance] using And.intro readable writable

structure FiniteCopyAccess (s : CPU) : Prop where
  sourceValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 9#5) 12).Valid
  destValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 288#64) 12).Valid
  separate : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 288#64) 12).Disjoint
    (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 9#5) 12)
  readWords : ∀ n < 12, (Crypto.RISCV64.Access.read
    (s.reg 9#5 + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true
  writeWords : ∀ n < 12, (Crypto.RISCV64.Access.write
    (s.reg 2#5 + 288#64 + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true
  readByte : (Crypto.RISCV64.Access.read (s.reg 2#5 + 288#64) .byte).permitted s.mem = true
  writeByte : (Crypto.RISCV64.Access.write (s.reg 2#5 + 288#64) .byte).permitted s.mem = true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem finite_prepare_with_access {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x118#64) (pcT : t.pc = base + 0x118#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5, 9#5] s t)
    (accessS : FiniteCopyAccess s) (accessT : FiniteCopyAccess t) :
    ∃ events, events.length ≤ 200 ∧ Replay base s events (execute clearFlags (runCopy (execute copySetup s) 12)) ∧
      Replay base t events (execute clearFlags (runCopy (execute copySetup t) 12)) := by
  have ps := finite_copy_positions base s pcS accessS.sourceValid accessS.destValid accessS.separate
  have pt := finite_copy_positions base t pcT accessT.sourceValid accessT.destValid accessT.separate
  have ds := finite_loop_grants s accessS.sourceValid accessS.destValid accessS.separate accessS.readWords accessS.writeWords
  have dt := finite_loop_grants t accessT.sourceValid accessT.destValid accessT.separate accessT.readWords accessT.writeWords
  have flow : PublicFlow [0#5, 2#5] (runCopy (execute copySetup s) 12) (runCopy (execute copySetup t) 12) := by
    refine ⟨ps.2.1.trans pt.2.1.symm, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact ps.2.2.trans ((same.regs 2#5 (by decide)).trans pt.2.2.symm)
  have masks : DataGrants clearFlags (runCopy (execute copySetup s) 12) := by
    apply finite_mask_grants
    · rw [ps.2.2]
      apply copy_keeps_permitted
      rw [(copy_setup_effect s).2.2.2.2]
      exact accessS.readByte
    · rw [ps.2.2]
      apply copy_keeps_permitted
      rw [(copy_setup_effect s).2.2.2.2]
      exact accessS.writeByte
  have maskt : DataGrants clearFlags (runCopy (execute copySetup t) 12) := by
    apply finite_mask_grants
    · rw [pt.2.2]
      apply copy_keeps_permitted
      rw [(copy_setup_effect t).2.2.2.2]
      exact accessT.readByte
    · rw [pt.2.2]
      apply copy_keeps_permitted
      rw [(copy_setup_effect t).2.2.2.2]
      exact accessT.writeByte
  exact finite_prepare_paired s t pcS pcT imageS imageT entryS entryT same ps.1 pt.1 ds dt ps.2.1 pt.2.1 flow masks maskt

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem finite_prepare_matches_input {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x118#64) (pcT : t.pc = base + 0x118#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5, 9#5] s t)
    (accessS : FiniteCopyAccess s) (accessT : FiniteCopyAccess t) :
    ∃ events, events.length ≤ 200 ∧ Replay base s events (execute clearFlags (runCopy (execute copySetup s) 12)) ∧
      Replay base t events (execute clearFlags (runCopy (execute copySetup t) 12)) ∧
      ARM64.readMemoryBytes (execute clearFlags (runCopy (execute copySetup s) 12)).mem (s.reg 2#5 + 288#64) =
        masked (ARM64.readMemoryBytes s.mem (s.reg 9#5)) ∧
      ARM64.readMemoryBytes (execute clearFlags (runCopy (execute copySetup t) 12)).mem (t.reg 2#5 + 288#64) =
        masked (ARM64.readMemoryBytes t.mem (t.reg 9#5)) := by
  obtain ⟨events, eventsLen, left, right⟩ := finite_prepare_with_access s t pcS pcT imageS imageT entryS entryT same accessS accessT
  exact ⟨events, eventsLen, left, right,
    prepared_encoding s accessS.sourceValid accessS.destValid accessS.separate,
    prepared_encoding t accessT.sourceValid accessT.destValid accessT.separate⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem finite_copy_flow (s t : CPU)
    (same : PublicFlow [0#5, 2#5, 9#5, 18#5, 19#5] s t) (n : Nat) :
    PublicFlow [0#5, 2#5, 9#5, 18#5, 19#5, 29#5, 30#5, 7#5]
      (runCopy (execute copySetup s) n) (runCopy (execute copySetup t) n) := by
  have initial := public_fragment (ops := copySetup)
    (selected := [0#5, 2#5, 9#5, 18#5, 19#5, 29#5, 30#5, 7#5]) (by decide +kernel) same
  induction n with
  | zero => exact initial.2
  | succ n ih =>
    exact (public_fragment (ops := copyLoop)
      (selected := [0#5, 2#5, 9#5, 18#5, 19#5, 29#5, 30#5, 7#5]) (by decide +kernel) ih).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem finite_prepared_flow (s t : CPU)
    (same : PublicFlow [0#5, 2#5, 9#5, 18#5, 19#5] s t) :
    PublicFlow [0#5, 2#5, 9#5, 18#5, 19#5]
      (execute clearFlags (runCopy (execute copySetup s) 12))
      (execute clearFlags (runCopy (execute copySetup t) 12)) := by
  exact (public_fragment (ops := clearFlags) (selected := [0#5, 2#5, 9#5, 18#5, 19#5])
    (by decide +kernel) (finite_copy_flow s t same 12)).2

#print axioms finite_setup_checked
#print axioms finite_loop_checked
#print axioms finite_mask_checked
#print axioms finite_loop_paired
#print axioms finite_copy_paired
#print axioms finite_mask_paired
#print axioms finite_prepare_paired
#print axioms finite_copy_positions
#print axioms finite_loop_grants
#print axioms finite_mask_grants
#print axioms finite_prepare_with_access
#print axioms finite_prepare_matches_input
#print axioms finite_copy_flow
#print axioms finite_prepared_flow

end Crypto.BlsG2Uncompress.RISCV64
