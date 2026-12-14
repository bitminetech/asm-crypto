import Proofs.AES128CTR.ARM64BitsliceReplay
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine routineImage run_append local_running_before)

private def publicBitsliceRegisters : List (BitVec 5) := [0#5, 1#5, 30#5]

private theorem public_after_branch {s t : Arm64.State} (same : PublicRegisters publicBitsliceRegisters s t)
    (offset : BitVec 64) : PublicRegisters publicBitsliceRegisters
      (s.setPC (s.pc + offset)) (t.setPC (t.pc + offset)) :=
  ⟨congrArg (· + offset) same.pc, same.stack, same.values⟩

private theorem bitslice_branch_public {s t : Arm64.State} (same : PublicRegisters publicBitsliceRegisters s t)
    (later : Bool) (liveS : s.status = .Running) (liveT : t.status = .Running) :
    (if later then bitsliceLastEvents s else bitsliceFirstEvents s) =
      (if later then bitsliceLastEvents t else bitsliceFirstEvents t) := by
  let branch (s : Arm64.State) (i : Arm64.Instr) := Crypto.ChaCha20.ARM64.execute i s
  cases later
  · have ready (u : Arm64.State) (live : u.status = .Running) : (branch u beforeBitTranspose).status = .Running := by
      change (runDecoded [beforeBitTranspose] u).status = _
      rw [before_bit_transpose_step]; split <;> exact live
    have trace := (public_transfer (outputs := publicBitsliceRegisters) (tail := []) same
      (by intro h; cases h) (by decide +kernel) (ready s liveS) (ready t liveT)).1
    exact congrArg (fun event => [event]) trace
  · have ready (u : Arm64.State) (live : u.status = .Running) : (branch u afterBitTranspose).status = .Running := by
      change (runDecoded [afterBitTranspose] u).status = _
      rw [after_bit_transpose_step]; split <;> exact live
    have trace := (public_transfer (outputs := publicBitsliceRegisters) (tail := []) same
      (by intro h; cases h) (by decide +kernel) (ready s liveS) (ready t liveT)).1
    exact congrArg (fun event => [event]) trace

set_option maxRecDepth 8192 in
private theorem bitslice_bits_public {base : BitVec 64} {s t : Arm64.State}
    (same : PublicRegisters publicBitsliceRegisters s t) (pc : s.pc = CtrRoutine.bitslice.address base + 0xe4#64)
    (left : TransposeMasks s) (right : TransposeMasks t) (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) :
    decodedEvents bitTransposeCode s = decodedEvents bitTransposeCode t ∧
      PublicRegisters publicBitsliceRegisters (runDecoded bitTransposeCode s) (runDecoded bitTransposeCode t) :=
  observed_fragment_public (routine := .bitslice) bitslice_native_bits_bound (by decide +kernel) (by decide +kernel)
    same pc codeS codeT ((bit_transpose_effect s left).2.2.2.1.trans liveS)
    ((bit_transpose_effect t right).2.2.2.1.trans liveT)

set_option maxRecDepth 8192 in
private theorem bitslice_bytes_public {base : BitVec 64} {s t : Arm64.State}
    (inverse : Bool) (same : PublicRegisters publicBitsliceRegisters s t)
    (pc : s.pc = CtrRoutine.bitslice.address base + BitVec.ofNat 64 (transposeByteOffset inverse))
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) :
    decodedEvents byteTransposeCode s = decodedEvents byteTransposeCode t ∧
      PublicRegisters publicBitsliceRegisters (runDecoded byteTransposeCode s) (runDecoded byteTransposeCode t) := by
  have bound : checkStraightLine (routineImage bitsliceInstructions) (transposeByteOffset inverse) byteTransposeCode = true := by
    cases inverse
    · exact bitslice_native_forward_bytes_bound
    · exact bitslice_native_inverse_bytes_bound
  exact observed_fragment_public (routine := .bitslice) bound (by decide +kernel) (by decide +kernel)
    same pc codeS codeT ((byte_transpose_effect s).2.2.1.trans liveS) ((byte_transpose_effect t).2.2.1.trans liveT)

private theorem bitslice_at_pc {base : BitVec 64} {s : Arm64.State} {offset delta target : BitVec 64}
    (pc : s.pc = CtrRoutine.bitslice.address base + offset) (sum : offset + delta = target) :
    (s.setPC (s.pc + delta)).pc = CtrRoutine.bitslice.address base + target := by
  change s.pc + delta = _
  rw [pc, BitVec.add_assoc, sum]

private theorem branches_preserve_masks (s : Arm64.State) (offset : BitVec 64) (m : TransposeMasks s) :
    TransposeMasks (s.setPC (s.pc + offset)) := ⟨m.distance7, m.distance14, m.distance28⟩

set_option maxRecDepth 8192 in
private theorem bitslice_forward_public {base : BitVec 64} {s t : Arm64.State}
    (same : PublicRegisters publicBitsliceRegisters s t) (pc : s.pc = CtrRoutine.bitslice.address base + 0x20#64)
    (masksS : TransposeMasks s) (masksT : TransposeMasks t)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) (forward : s.readReg64 .x1 = 0#64) :
    bitsliceBodyEvents s = bitsliceBodyEvents t := by
  let first := s.setPC (s.pc + 0xc4#64)
  let other := t.setPC (t.pc + 0xc4#64)
  let bitsS := runDecoded bitTransposeCode first
  let bitsT := runDecoded bitTransposeCode other
  have direction : s.readReg64 .x1 = t.readReg64 .x1 := same.values 1#5 (by decide +kernel)
  have forwardT := direction.symm.trans forward
  have atBits : first.pc = CtrRoutine.bitslice.address base + 0xe4#64 := bitslice_at_pc pc (by decide)
  have publicFirst := public_after_branch same 0xc4#64
  have startS := bitslice_select_replay base s false pc liveS codeS
  have startT := bitslice_select_replay base t false (same.pc.symm.trans pc) liveT codeT
  have readyS : CtrNativeRun base s (bitsliceFirstEvents s) first := by simpa [forward] using startS
  have readyT : CtrNativeRun base t (bitsliceFirstEvents t) other := by simpa [forwardT] using startT
  have mS := branches_preserve_masks s 0xc4#64 masksS
  have mT := branches_preserve_masks t 0xc4#64 masksT
  have cS := readyS.keeps_code codeS
  have cT := readyT.keeps_code codeT
  obtain ⟨middle, sameBits⟩ := bitslice_bits_public publicFirst atBits mS mT liveS liveT cS cT
  obtain ⟨bitRunS, bitLiveS, bitPCS, modeS⟩ := bitslice_bits_replay base first mS atBits liveS cS
  obtain ⟨bitRunT, bitLiveT, bitPCT, modeT⟩ := bitslice_bits_replay base other mT
    (publicFirst.pc.symm.trans atBits) liveT cT
  have endBitsS := bitRunS.keeps_code cS
  have endBitsT := bitRunT.keeps_code cT
  have nextS := bitslice_select_replay base bitsS true bitPCS bitLiveS endBitsS
  have nextT := bitslice_select_replay base bitsT true bitPCT bitLiveT endBitsT
  have selectedS : CtrNativeRun base bitsS (bitsliceLastEvents bitsS) (bitsS.setPC (bitsS.pc + 4#64)) := by
    simpa [show bitsS.readReg64 .x1 = 0#64 from modeS.trans forward] using nextS
  have selectedT : CtrNativeRun base bitsT (bitsliceLastEvents bitsT) (bitsT.setPC (bitsT.pc + 4#64)) := by
    simpa [show bitsT.readReg64 .x1 = 0#64 from modeT.trans forwardT] using nextT
  have afterBranch : (bitsS.setPC (bitsS.pc + 4#64)).pc =
      CtrRoutine.bitslice.address base + BitVec.ofNat 64 (transposeByteOffset false) :=
    bitslice_at_pc bitPCS (by decide)
  have back := (bitslice_bytes_public false (public_after_branch sameBits 4#64) afterBranch bitLiveS bitLiveT
    (selectedS.keeps_code endBitsS) (selectedT.keeps_code endBitsT)).1
  have head := bitslice_branch_public same false liveS liveT
  have tail := bitslice_branch_public sameBits true bitLiveS bitLiveT
  simp only [bitsliceBodyEvents, if_pos forward, if_pos forwardT]
  exact congrArg₂ List.append (congrArg₂ List.append head middle) (congrArg₂ List.append tail back)

set_option maxRecDepth 8192 in
private theorem bitslice_inverse_public {base : BitVec 64} {s t : Arm64.State}
    (same : PublicRegisters publicBitsliceRegisters s t) (pc : s.pc = CtrRoutine.bitslice.address base + 0x20#64)
    (masksS : TransposeMasks s) (masksT : TransposeMasks t)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) (inverse : s.readReg64 .x1 ≠ 0#64) :
    bitsliceBodyEvents s = bitsliceBodyEvents t := by
  let first := s.setPC (s.pc + 4#64)
  let other := t.setPC (t.pc + 4#64)
  let bytesS := runDecoded byteTransposeCode first
  let bytesT := runDecoded byteTransposeCode other
  have direction : s.readReg64 .x1 = t.readReg64 .x1 := same.values 1#5 (by decide +kernel)
  have inverseT : t.readReg64 .x1 ≠ 0#64 := direction ▸ inverse
  have publicFirst := public_after_branch same 4#64
  have atBytes : first.pc = CtrRoutine.bitslice.address base + BitVec.ofNat 64 (transposeByteOffset true) :=
    bitslice_at_pc pc (by decide)
  have startS := bitslice_select_replay base s false pc liveS codeS
  have startT := bitslice_select_replay base t false (same.pc.symm.trans pc) liveT codeT
  have readyS : CtrNativeRun base s (bitsliceFirstEvents s) first := by simpa [inverse] using startS
  have readyT : CtrNativeRun base t (bitsliceFirstEvents t) other := by simpa [inverseT] using startT
  have cS := readyS.keeps_code codeS
  have cT := readyT.keeps_code codeT
  obtain ⟨middle, sameBytes⟩ := bitslice_bytes_public true publicFirst atBytes liveS liveT cS cT
  obtain ⟨byteRunS, byteLiveS, bytePCS, regsS⟩ := bitslice_bytes_replay base first true atBytes liveS cS
  obtain ⟨byteRunT, byteLiveT, _, regsT⟩ := bitslice_bytes_replay base other true (publicFirst.pc.symm.trans atBytes) liveT cT
  have atBits : bytesS.pc = CtrRoutine.bitslice.address base + 0xe4#64 := by
    rw [bytePCS, atBytes, BitVec.add_assoc]; rfl
  have mS : TransposeMasks bytesS := ⟨(regsS 11 (by unfold outsideWords; decide)).trans masksS.distance7,
    (regsS 12 (by unfold outsideWords; decide)).trans masksS.distance14, (regsS 13 (by unfold outsideWords; decide)).trans masksS.distance28⟩
  have mT : TransposeMasks bytesT := ⟨(regsT 11 (by unfold outsideWords; decide)).trans masksT.distance7,
    (regsT 12 (by unfold outsideWords; decide)).trans masksT.distance14, (regsT 13 (by unfold outsideWords; decide)).trans masksT.distance28⟩
  obtain ⟨transposed, sameBits⟩ := bitslice_bits_public sameBytes atBits mS mT byteLiveS byteLiveT
    (byteRunS.keeps_code cS) (byteRunT.keeps_code cT)
  have doneS := (bit_transpose_effect bytesS mS).2.2.2.1.trans byteLiveS
  have doneT := (bit_transpose_effect bytesT mT).2.2.2.1.trans byteLiveT
  have head := bitslice_branch_public same false liveS liveT
  have tail := bitslice_branch_public sameBits true doneS doneT
  simp only [bitsliceBodyEvents, if_neg inverse, if_neg inverseT]
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append head middle) transposed) tail

private theorem bitslice_body_public {base : BitVec 64} {s t : Arm64.State}
    (same : PublicRegisters publicBitsliceRegisters s t) (pc : s.pc = CtrRoutine.bitslice.address base + 0x20#64)
    (masksS : TransposeMasks s) (masksT : TransposeMasks t)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) : bitsliceBodyEvents s = bitsliceBodyEvents t := by
  by_cases forward : s.readReg64 .x1 = 0#64
  · exact bitslice_forward_public same pc masksS masksT liveS liveT codeS codeT forward
  · exact bitslice_inverse_public same pc masksS masksT liveS liveT codeS codeT forward

set_option maxRecDepth 8192 in
private theorem bitslice_input_public {base : BitVec 64} {s t : Arm64.State}
    (same : PublicRegisters publicBitsliceRegisters s t) (pc : s.pc = CtrRoutine.bitslice.address base)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem)
    (readsS : BitsliceReads s) (readsT : BitsliceReads t)
    (sameDirection : s.mem.read64 (s.readReg64 .x1) = t.mem.read64 (t.readReg64 .x1))
    (liveS : (runDecoded bitsliceInputCode s).status = .Running)
    (liveT : (runDecoded bitsliceInputCode t).status = .Running) :
    decodedEvents bitsliceInputCode s = decodedEvents bitsliceInputCode t ∧
      PublicRegisters publicBitsliceRegisters (runDecoded bitsliceInputCode s) (runDecoded bitsliceInputCode t) := by
  let direction : Arm64.Instr := .ldr .W64 .X64 false .x1 (.Offset .x1 0)
  let frontCode := bitsliceInputCode.take 7
  have shape : bitsliceInputCode = frontCode ++ [direction] := rfl
  have prefixLive (u : Arm64.State) (live : (runDecoded bitsliceInputCode u).status = .Running) :
      (runDecoded frontCode u).status = .Running := by
    rw [shape, run_append] at live
    exact local_running_before direction (by decide +kernel) _ live
  have atS := pc.trans (BitVec.add_zero _).symm
  have atT := same.pc.symm.trans atS
  have checked : checkStraightLine (routineImage bitsliceInstructions) 0 frontCode = true := by decide +kernel
  have first := replay_observed_fragment (routine := .bitslice) checked atS codeS (prefixLive s liveS)
  have second := replay_observed_fragment (routine := .bitslice) checked atT codeT (prefixLive t liveT)
  have lead : frontCode = .adr false .x10 0xbc8#64 :: frontCode.drop 1 := rfl
  rw [lead] at first second
  obtain ⟨observed, publicPrefix⟩ := replay_public_after_transfer (outputs := 10#5 :: publicBitsliceRegisters)
    first second same (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [← lead] at observed publicPrefix
  rw [shape, run_append] at liveS liveT ⊢
  obtain ⟨last, publicOut, _⟩ := public_transfer (outputs := [0#5, 30#5]) (tail := []) publicPrefix
    (by intro h; cases h) (by decide +kernel) liveS liveT
  refine ⟨?_, ⟨publicOut.pc, publicOut.stack, ?_⟩⟩
  · rw [decodedEvents_append, decodedEvents_append, observed]
    exact congrArg (_ ++ ·) (congrArg (fun e => [e]) last)
  · intro r member
    simp only [publicBitsliceRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact publicOut.values 0 (by decide)
    · have left := (bitslice_load_effect s readsS).2.2.2.1
      have right := (bitslice_load_effect t readsT).2.2.2.1
      rw [shape, run_append] at left right
      exact left.trans (sameDirection.trans right.symm)
    · exact publicOut.values 30 (by decide)

set_option maxRecDepth 8192 in
theorem bitslice_public_trace {base : BitVec 64} {s t : Arm64.State}
    (same : PublicRegisters [0#5, 1#5, 30#5] s t) (pc : s.pc = CtrRoutine.bitslice.address base)
    (readsS : BitsliceReads s) (readsT : BitsliceReads t)
    (sameDirection : s.mem.read64 (s.readReg64 .x1) = t.mem.read64 (t.readReg64 .x1))
    (writesS : ∀ i : Fin 8, s.mem.canWrite (bitsliceBuffer s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writesT : ∀ i : Fin 8, t.mem.canWrite (bitsliceBuffer t + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) : bitsliceEvents s = bitsliceEvents t := by
  let startS := runDecoded bitsliceInputCode s
  let startT := runDecoded bitsliceInputCode t
  let bodyS := bitsliceBody startS
  let bodyT := bitsliceBody startT
  obtain ⟨_, maskS, _, _, _, _, statusS, _, cursorS⟩ := bitslice_load_effect s readsS
  obtain ⟨_, maskT, _, _, _, _, statusT, _, cursorT⟩ := bitslice_load_effect t readsT
  have atS := pc.trans (BitVec.add_zero _).symm
  have atT := same.pc.symm.trans atS
  have activeS := statusS.trans liveS
  have activeT := statusT.trans liveT
  have readS := native_observed_fragment (routine := .bitslice) bitslice_io_bound.1 atS codeS activeS
  have readT := native_observed_fragment (routine := .bitslice) bitslice_io_bound.1 atT codeT activeT
  have pcS : startS.pc = CtrRoutine.bitslice.address base + 0x20#64 := cursorS.trans (congrArg (· + 32#64) pc)
  have pcT : startT.pc = CtrRoutine.bitslice.address base + 0x20#64 := cursorT.trans (congrArg (· + 32#64) (same.pc.symm.trans pc))
  obtain ⟨head, publicStart⟩ := bitslice_input_public same pc codeS codeT readsS readsT sameDirection activeS activeT
  have headCodeS := readS.keeps_code codeS
  have headCodeT := readT.keeps_code codeT
  have middle := bitslice_body_public publicStart pcS maskS maskT activeS activeT headCodeS headCodeT
  have transformS := bitslice_body_replay base startS maskS pcS activeS headCodeS
  have transformT := bitslice_body_replay base startT maskT pcT activeT headCodeT
  obtain ⟨_, regsS, _, _, spS, outS⟩ := bitslice_body_effect startS maskS
  obtain ⟨_, regsT, _, _, spT, outT⟩ := bitslice_body_effect startT maskT
  have storePC : bodyS.pc = CtrRoutine.bitslice.address base + 0x328#64 := by
    rw [outS, pcS, BitVec.add_assoc]
    rfl
  have publicStore : PublicRegisters publicBitsliceRegisters bodyS bodyT := by
    refine ⟨outS.trans ((congrArg (· + 0x308#64) publicStart.pc).trans outT.symm),
      spS.trans (publicStart.stack.trans spT.symm), ?_⟩
    intro r member
    have saved : outsideWords r := by
      simp only [publicBitsliceRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> unfold outsideWords <;> decide
    exact (regsS r saved).trans ((publicStart.values r member).trans (regsT r saved).symm)
  have completeS : (runDecoded bitsliceOutputCode bodyS).status = .Running := (bitslice_effect s readsS writesS).2.2.2.trans liveS
  have completeT : (runDecoded bitsliceOutputCode bodyT).status = .Running := (bitslice_effect t readsT writesT).2.2.2.trans liveT
  have back := (observed_fragment_public (routine := .bitslice) bitslice_io_bound.2 (by decide +kernel) (by decide +kernel)
    publicStore storePC (transformS.keeps_code headCodeS) (transformT.keeps_code headCodeT) completeS completeT).1
  exact congrArg₂ List.append (congrArg₂ List.append head middle) back

end Crypto.AES128CTR.ARM64
