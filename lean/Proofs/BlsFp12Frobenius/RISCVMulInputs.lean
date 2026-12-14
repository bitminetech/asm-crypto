import Proofs.BlsFp12Frobenius.RISCVContext

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (Addr CPU Memory)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_scope restricted_exec restricted_read8 restricted_read64
  restrict_reads restrict_writes)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

structure MultiplyReady (base : Addr) (initial s : CPU) (i : Fin 6) : Prop where
  pc : s.pc = multiplySite base
  dst : s.reg 12#5 = laneAddr (output initial) i
  temp : s.reg 10#5 = scratch initial
  factor : s.reg 11#5 = laneAddr (powers base) (degree i)
  sp : s.reg 2#5 = scratch initial
  link : s.reg 1#5 = base + 122#64
  canonical : (readFp2 s.mem (scratch initial)).canonical

theorem code_extent {base : Addr} {s : CPU} (pc : s.pc = multiplySite base)
    (image : BlsFp2MulStandard.RISCV64.Image) :
    BlsFp2MulStandard.RISCV64.extent s image = (Image.multiply image).region base := by
  cases image <;> simp only [BlsFp2MulStandard.RISCV64.extent, BlsFp2MulStandard.RISCV64.Image.addr, Image.region,
    Image.base, Image.bytes, pc]

theorem view_words (sc : BorrowScope) (m : Memory) (a : Addr) :
    BlsFpNeg.ARM64.readWords (restrictMem sc m) a = BlsFpNeg.ARM64.readWords m a := by
  simp only [BlsFpNeg.ARM64.readWords, restricted_read64]

theorem view_fp2 (sc : BorrowScope) (m : Memory) (a : Addr) :
    readFp2 (restrictMem sc m) a = readFp2 m a := by
  simp only [readFp2, view_words]

theorem site_link_aligned {base : Addr} (c : Invocation base) (n : Nat) (offset : n % 2 = 0) :
    (base + BitVec.ofNat 64 n).toNat % 2 = 0 :=
  aligned_offset (by decide : 2 ∣ 2^64) (c.even .wrapper) offset

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
noncomputable def multiply_inputs {base : Addr} (c : Invocation base) {s : CPU} {events}
    (prior : Path base c.cpu events s) (i : Fin 6) (ready : MultiplyReady base c.cpu s i) :
    BlsFp2MulStandard.RISCV64.Invocation (multiplySite base) := by
  apply BlsFp2MulStandard.RISCV64.clipped
  let curr := s
  have ri (j : BlsFp2MulStandard.RISCV64.Image) : BlsFp2MulStandard.RISCV64.extent curr j = (Image.multiply j).region base :=
    code_extent ready.pc j
  have addr (j : BlsFp2MulStandard.RISCV64.Image) : j.addr curr = (Image.multiply j).base base :=
    congrArg Region.base (ri j)
  have rd : BlsFp2MulStandard.RISCV64.destination curr = fp2Region (laneAddr (output c.cpu) i) :=
    congrArg fp2Region ready.dst
  have ra : BlsFp2MulStandard.RISCV64.leftInput curr = temporary c.cpu := by
    rw [temporary_region]
    exact congrArg fp2Region ready.temp
  have rb : BlsFp2MulStandard.RISCV64.rightInput curr = fp2Region (laneAddr (powers base) (degree i)) :=
    congrArg fp2Region ready.factor
  have rs : BlsFp2MulStandard.RISCV64.stack curr = child c.cpu := callee_stack ready.sp
  have rp (op : BlsFp2MulStandard.Operation) :
      BlsFp2MulStandard.RISCV64.constants curr op = Table.region base (.pool op) := by
    cases op <;> simp only [curr, BlsFp2MulStandard.RISCV64.constants, ready.pc, Table.region]
  have leftValid := temporary_valid c
  have rightValid := lane_valid (c.tableValid .powers) (degree i)
  have resultValid := lane_valid c.outputValid i
  have stackValid := child_valid c
  have antiResultLeft : (fp2Region (laneAddr (output c.cpu) i)).Disjoint (temporary c.cpu) := by
    intro p h
    exact c.stackOutput p ⟨temporary_inside c p h.2, lane_inside c.outputValid i p h.1⟩
  have antiResultRight : (fp2Region (laneAddr (output c.cpu) i)).Disjoint (fp2Region (laneAddr (powers base) (degree i))) := by
    intro p h
    exact c.outputTable .powers p ⟨lane_inside c.outputValid i p h.1, lane_inside (c.tableValid .powers) (degree i) p h.2⟩
  have parent := prior.images c
  have placed : BlsFp2MulStandard.RISCV64.Placed curr curr := by
    refine ⟨?_, ?_, ?_⟩
    · intro j; rw [addr]; exact parent.loaded (.multiply j)
    · intro j; rw [addr]; exact parent.execute (.multiply j)
    · intro j; rw [addr]; exact c.even (.multiply j)
  have readLeft := prior.read_window c leftValid (fun p h => c.stackRead p (temporary_inside c p h))
    (by rw [temporary_base]; exact scratch_aligned8 c)
  have readRight := prior.read_window c rightValid
    (fun p h => c.tableRead .powers p (lane_inside (c.tableValid .powers) (degree i) p h))
    (aligned_lane c.powersAligned (degree i))
  have readPool (op) := prior.read_window c (c.tableValid (.pool op)) (c.tableRead (.pool op)) (c.poolAlign op)
  have readStack := prior.read_window c stackValid (fun p h => c.stackRead p (child_inside c p h))
    (by
      simp only [child, slice, stack, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      change (c.cpu.reg 2#5 - 512#64).toNat % 8 = 0
      have aligned : (c.cpu.reg 2#5).toNat % 8 = 0 := by
        rw [← Nat.mod_mod_of_dvd (c.cpu.reg 2#5).toNat (by decide : 8 ∣ 16), c.stackAligned]
      rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, aligned]
      decide)
  have writeDst := prior.write_window c resultValid
    (fun p h => c.outputWrite p (lane_inside c.outputValid i p h)) (aligned_lane c.outputAligned i)
  have writeStack := prior.write_window c stackValid (fun p h => c.stackWrite p (child_inside c p h))
    (by
      simp only [child, slice, stack, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      change (c.cpu.reg 2#5 - 512#64).toNat % 8 = 0
      have aligned : (c.cpu.reg 2#5).toNat % 8 = 0 := by
        rw [← Nat.mod_mod_of_dvd (c.cpu.reg 2#5).toNat (by decide : 8 ∣ 16), c.stackAligned]
      rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, aligned]
      decide)
  refine {
    cpu := curr
    pc := ready.pc
    placed := placed
    grants := ?_
    codeValid := fun j => (ri j).symm ▸ c.codeValid (.multiply j)
    constantValid := fun op => (rp op).symm ▸ c.tableValid (.pool op)
    leftValid := ra.symm ▸ leftValid
    rightValid := rb.symm ▸ rightValid
    resultValid := rd.symm ▸ resultValid
    stackValid := rs.symm ▸ stackValid
    stackSepCode := by
      intro j; rw [rs, ri]
      exact fun p h => c.stackCode (.multiply j) p ⟨child_inside c p h.1, h.2⟩
    stackSepPool := by
      intro op; rw [rs, rp]
      exact fun p h => c.stackTable (.pool op) p ⟨child_inside c p h.1, h.2⟩
    stackSepLeft := by rw [rs, ra]; exact temporary_child c
    stackSepRight := by
      rw [rs, rb]
      exact fun p h => c.stackTable .powers p ⟨child_inside c p h.1, lane_inside (c.tableValid .powers) _ p h.2⟩
    stackSepResult := by
      rw [rs, rd]
      exact fun p h => c.stackOutput p ⟨child_inside c p h.1, lane_inside c.outputValid i p h.2⟩
    resultSepCode := by
      intro j; rw [rd, ri]
      exact fun p h => c.outputCode (.multiply j) p ⟨lane_inside c.outputValid i p h.1, h.2⟩
    resultSepPool := by
      intro op; rw [rd, rp]
      exact fun p h => c.outputTable (.pool op) p ⟨lane_inside c.outputValid i p h.1, h.2⟩
    outputLeft := by rw [rd, ra]; exact antiResultLeft
    outputRight := by rw [rd, rb]; exact antiResultRight
    leftCanonical := ?_
    rightCanonical := ?_
    alignedStack := by change (s.reg 2#5).toNat % 16 = 0; rw [ready.sp]; exact scratch_aligned c
    alignedReturn := by change (s.reg 1#5).toNat % 2 = 0; rw [ready.link]; exact site_link_aligned c 122 rfl
    alignedResult := by rw [rd]; exact aligned_lane c.outputAligned i
    alignedLeft := by rw [ra, temporary_base]; exact scratch_aligned8 c
    alignedRight := by rw [rb]; exact aligned_lane c.powersAligned (degree i)
    modulusValue := by intro op; rw [rp]; exact prior.modulus c op
    negInverseValue := by rw [rp]; exact prior.inverse c
  }
  · exact ⟨ra.symm ▸ readLeft, rb.symm ▸ readRight, fun op => (rp op).symm ▸ readPool op,
      rd.symm ▸ writeDst, rs.symm ▸ readStack, rs.symm ▸ writeStack⟩
  · rw [ra, temporary_base]
    exact ready.canonical
  · rw [rb]
    change (readFp2 s.mem (laneAddr (powers base) (degree i))).canonical
    rw [prior.powers c]
    exact table_canonical (degree i)

end Crypto.BlsFp12Frobenius.RISCV64
