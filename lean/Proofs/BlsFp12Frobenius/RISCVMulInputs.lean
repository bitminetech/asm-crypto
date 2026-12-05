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
  dst : s.reg 10#5 = laneAddr (output initial) i
  temp : s.reg 11#5 = scratch initial
  factor : s.reg 12#5 = laneAddr (powers base) (degree i)
  sp : s.reg 2#5 = scratch initial
  link : s.reg 1#5 = base + 122#64
  canonical : (readFp2 s.mem (scratch initial)).canonical

theorem code_extent {base : Addr} {s : CPU} (pc : s.pc = multiplySite base)
    (image : BlsFp2Mul.RISCV64.Image) :
    BlsFp2Mul.RISCV64.extent s image = (Image.multiply image).region base := by
  cases image <;> simp only [BlsFp2Mul.RISCV64.extent, BlsFp2Mul.RISCV64.Image.addr, Image.region,
    Image.base, Image.bytes, pc]

theorem view_words (sc : BorrowScope) (m : Memory) (a : Addr) :
    BlsFpNeg.ARM64.readWords (restrictMem sc m) a = BlsFpNeg.ARM64.readWords m a := by
  simp only [BlsFpNeg.ARM64.readWords, restricted_read64]

theorem view_fp2 (sc : BorrowScope) (m : Memory) (a : Addr) :
    readFp2 (restrictMem sc m) a = readFp2 m a := by
  simp only [readFp2, view_words]

theorem table_aligned {base : Addr} (c : Invocation base) : (Table.region base .pool).base.toNat % 8 = 0 := by
  rw [pool_matches]
  exact aligned_offset (by decide : 8 ∣ 2^64) c.negateAligned (by decide)

theorem site_link_aligned {base : Addr} (c : Invocation base) (n : Nat) (offset : n % 2 = 0) :
    (base + BitVec.ofNat 64 n).toNat % 2 = 0 :=
  aligned_offset (by decide : 2 ∣ 2^64) (c.even .wrapper) offset

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
noncomputable def multiply_inputs {base : Addr} (c : Invocation base) {s : CPU} {events}
    (prior : Path base c.cpu events s) (i : Fin 6) (ready : MultiplyReady base c.cpu s i) :
    BlsFp2Mul.RISCV64.Invocation (multiplySite base) := by
  let sc := BlsFp2Mul.RISCV64.parameters s
  let curr := view sc s
  have ri (j : BlsFp2Mul.RISCV64.Image) : BlsFp2Mul.RISCV64.extent curr j = (Image.multiply j).region base :=
    code_extent ready.pc j
  have addr (j : BlsFp2Mul.RISCV64.Image) : j.addr curr = (Image.multiply j).base base :=
    congrArg Region.base (ri j)
  have rd : BlsFp2Mul.RISCV64.destination curr = fp2Region (laneAddr (output c.cpu) i) :=
    congrArg fp2Region ready.dst
  have ra : BlsFp2Mul.RISCV64.left curr = temporary c.cpu := by
    rw [temporary_region]
    exact congrArg fp2Region ready.temp
  have rb : BlsFp2Mul.RISCV64.right curr = fp2Region (laneAddr (powers base) (degree i)) :=
    congrArg fp2Region ready.factor
  have rs : BlsFp2Mul.RISCV64.stack curr = child c.cpu := callee_stack ready.sp
  have rp : BlsFp2Mul.RISCV64.constants curr = Table.region base .pool := by
    change (⟨s.pc + 34520#64, 56⟩ : Region) = _
    rw [ready.pc]
    rfl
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
  have protectedInput {p : Addr}
      (h : (BlsFp2Mul.RISCV64.left curr).Contains p ∨ (BlsFp2Mul.RISCV64.right curr).Contains p) :
      sc.protected p := by
    by_cases dest : (BlsFp2Mul.RISCV64.destination curr).Contains p
    · exact .inr (.inl dest)
    · exact .inl (.inr (.inr ⟨h, dest⟩))
  have heldCode (j : BlsFp2Mul.RISCV64.Image) (n : Nat) (fit : n < byteLength j.bytes + 2) :
      sc.protected (j.addr curr + BitVec.ofNat 64 n) := by
    refine .inl (.inl ⟨j, ?_⟩)
    change (BlsFp2Mul.RISCV64.extent curr j).Contains (j.addr curr + BitVec.ofNat 64 n)
    rw [ri, addr]
    exact caller_region_contains_offset _ (c.codeValid (.multiply j)) _ fit
  have placed : BlsFp2Mul.RISCV64.Placed curr curr := by
    refine ⟨?_, ?_, ?_⟩
    · intro j n fit
      change UInt8.ofBitVec ((restrictMem sc s.mem).read8 (j.addr curr + BitVec.ofNat 64 n)) = _
      rw [restricted_read8, addr]
      exact parent.loaded (.multiply j) n fit
    · intro j
      change (restrictMem sc s.mem).canExec (j.addr curr) (byteLength j.bytes + 2) = true
      rw [restricted_exec (heldCode j), addr]
      exact parent.execute (.multiply j)
    · intro j; rw [addr]; exact c.even (.multiply j)
  have readLeft := prior.read_window c leftValid (fun p h => c.stackRead p (temporary_inside c p h))
    (by rw [temporary_base]; exact scratch_aligned8 c)
  have readRight := prior.read_window c rightValid
    (fun p h => c.tableRead .powers p (lane_inside (c.tableValid .powers) (degree i) p h))
    (aligned_lane c.powersAligned (degree i))
  have readPool := prior.read_window c (c.tableValid .pool) (c.tableRead .pool) (table_aligned c)
  have readStack := prior.read_window c stackValid (fun p h => c.stackRead p (child_inside c p h))
    (by
      simp only [child, slice, stack, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      change (c.cpu.reg 2#5 - 592#64).toNat % 8 = 0
      have aligned : (c.cpu.reg 2#5).toNat % 8 = 0 := by
        rw [← Nat.mod_mod_of_dvd (c.cpu.reg 2#5).toNat (by decide : 8 ∣ 16), c.stackAligned]
      rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, aligned]
      decide)
  have writeDst := prior.write_window c resultValid
    (fun p h => c.outputWrite p (lane_inside c.outputValid i p h)) (aligned_lane c.outputAligned i)
  have writeStack := prior.write_window c stackValid (fun p h => c.stackWrite p (child_inside c p h))
    (by
      simp only [child, slice, stack, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      change (c.cpu.reg 2#5 - 592#64).toNat % 8 = 0
      have aligned : (c.cpu.reg 2#5).toNat % 8 = 0 := by
        rw [← Nat.mod_mod_of_dvd (c.cpu.reg 2#5).toNat (by decide : 8 ∣ 16), c.stackAligned]
      rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, aligned]
      decide)
  refine {
    cpu := curr
    pc := ready.pc
    placed := placed
    grants := ?_
    authority := restricted_scope sc s.mem
    codeValid := fun j => (ri j).symm ▸ c.codeValid (.multiply j)
    constantValid := rp.symm ▸ c.tableValid .pool
    leftValid := ra.symm ▸ leftValid
    rightValid := rb.symm ▸ rightValid
    resultValid := rd.symm ▸ resultValid
    stackValid := rs.symm ▸ stackValid
    stackSepCode := by
      intro j; rw [rs, ri]
      exact fun p h => c.stackCode (.multiply j) p ⟨child_inside c p h.1, h.2⟩
    stackSepPool := by
      rw [rs, rp]
      exact fun p h => c.stackTable .pool p ⟨child_inside c p h.1, h.2⟩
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
      rw [rd, rp]
      exact fun p h => c.outputTable .pool p ⟨lane_inside c.outputValid i p h.1, h.2⟩
    leftAlias := by rw [rd, ra]; exact .inr antiResultLeft
    rightAlias := by rw [rd, rb]; exact .inr antiResultRight
    leftCanonical := ?_
    rightCanonical := ?_
    alignedStack := by change (s.reg 2#5).toNat % 16 = 0; rw [ready.sp]; exact scratch_aligned c
    alignedReturn := by change (s.reg 1#5).toNat % 2 = 0; rw [ready.link]; exact site_link_aligned c 122 rfl
    alignedResult := by rw [rd]; exact aligned_lane c.outputAligned i
    alignedLeft := by rw [ra, temporary_base]; exact scratch_aligned8 c
    alignedRight := by rw [rb]; exact aligned_lane c.powersAligned (degree i)
    modulusValue := by rw [rp]; exact (view_words sc s.mem _).trans (prior.modulus c)
    negInverseValue := by rw [rp]; exact (restricted_read64 _ _ _).trans (prior.inverse c)
  }
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact restrict_reads (ra.symm ▸ leftValid) (ra.symm ▸ readLeft) (fun _ h => protectedInput (.inl h))
    · exact restrict_reads (rb.symm ▸ rightValid) (rb.symm ▸ readRight) (fun _ h => protectedInput (.inr h))
    · exact restrict_reads (rp.symm ▸ c.tableValid .pool) (rp.symm ▸ readPool) (fun _ h => .inl (.inr (.inl h)))
    · exact restrict_writes (rd.symm ▸ resultValid) (rd.symm ▸ writeDst) (fun _ h => .inl h)
    · exact restrict_reads (rs.symm ▸ stackValid) (rs.symm ▸ readStack) (fun _ h => .inr (.inr h))
    · exact restrict_writes (rs.symm ▸ stackValid) (rs.symm ▸ writeStack) (fun _ h => .inr h)
  · rw [ra, temporary_base]
    change (readFp2 (restrictMem sc s.mem) (scratch c.cpu)).canonical
    rw [view_fp2]
    exact ready.canonical
  · rw [rb]
    change (readFp2 (restrictMem sc s.mem) (laneAddr (powers base) (degree i))).canonical
    rw [view_fp2, prior.powers c]
    exact table_canonical (degree i)

end Crypto.BlsFp12Frobenius.RISCV64
