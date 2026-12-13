import Proofs.KzgValidateG1.RISCVLoops
import Proofs.KzgValidateG1.RISCVClose
import Proofs.BlsG1Uncompress.InfinityStoreValues

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region)
open Crypto.BlsG1Uncompress.RISCV64 (readPoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords slice slice_valid slice_inside slices_disjoint words_agree)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsG1Uncompress (infinity_stored_values)

def infinityTrace (base dst : Addr) : List Event :=
  copySetupTrace base false ++ copyTracePrefix base (oneBase base) dst false 6 ++
    copySetupTrace base true ++ copyTracePrefix base (oneBase base) (dst + 48#64) true 6 ++
    zeroSetupTrace base ++ zeroTracePrefix base (dst + 96#64) 6 ++ [observedAt base 196 2]

private theorem copy_ready (base : Addr) (y : Bool) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (copyInitOffset y)) :
    let u := run (copySetup y) s
    u.pc = base + BitVec.ofNat 64 (copyLoopOffset y) ∧ u.reg 29#5 = oneBase base ∧
    u.reg 30#5 = s.reg 18#5 + (if y then 48#64 else 0#64) ∧ u.reg 7#5 = 6#64 ∧
    Stable s u ∧ u.mem = s.mem := by
  have atPC : s.pc = base + (if y then 142#64 else 108#64) := by
    cases y <;> exact pc
  have prep := copy_setup y base s atPC
  rw [prep]
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, rfl⟩ <;>
    cases y <;> simp (config := {decide := true}) [copyInitOffset, copyLoopOffset, pc, BitVec.add_assoc]

private theorem zero_ready (base : Addr) (s : CPU) (pc : s.pc = base + 178#64) :
    let u := run zeroSetup s
    u.pc = base + 184#64 ∧ u.reg 30#5 = s.reg 18#5 + 96#64 ∧ u.reg 7#5 = 6#64 ∧
    Stable s u ∧ u.mem = s.mem := by
  rw [zero_setup]
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, rfl⟩ <;>
    simp (config := {decide := true}) [pc, BitVec.add_assoc]

private theorem success_effect (s : CPU) :
    let t := success.step s
    t.pc = s.pc + 2#64 ∧ t.reg 10#5 = 0#64 ∧ Stable s t ∧ t.mem = s.mem := by
  simp only [success, scalar, Operation.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  refine ⟨rfl, ?_, ⟨?_, ?_, ?_, ?_⟩, rfl⟩ <;> simp (config := {decide := true})
  exact Crypto.RISCV64.reg_zero s

private theorem coordinate {base : Addr} {s : CPU} (r : Resources base s)
    (off : Nat) (fits : off + 48 ≤ 144) :
    (copiedRegion (s.reg 11#5 + BitVec.ofNat 64 off) 6).Valid :=
  slice_valid (output s) off 48 r.outputValid fits (by decide)

private theorem point_eq (mem : Arm64.Memory) (dst : Addr)
    (x : (readWords mem dst).bytes = nativeOne)
    (y : (readWords mem (dst + 48#64)).bytes = nativeOne)
    (z : (readWords mem (dst + 96#64)).bytes = EthLib.Base.ByteOrder.toLE 48 0) :
    readPoint mem dst = infinityPoint := by
  unfold readPoint infinityPoint
  rw [x, y, z]

theorem point_stored {base : Addr} {s : CPU} (r : Resources base s) (m : Arm64.Memory)
    (one : (readWords m (oneBase base)).bytes = nativeOne) :
    let p := s.reg 11#5
    let m1 := copyWords m p (oneBase base) 6
    let m2 := copyWords m1 (p + 48#64) (oneBase base) 6
    let m3 := writeWords m2 (p + 96#64) (fun _ => 0#64) 6
    readPoint m3 p = infinityPoint := by
  let p := s.reg 11#5
  let src := oneBase base
  let x := copiedRegion p 6
  let y := copiedRegion (p + 48#64) 6
  let z := copiedRegion (p + 96#64) 6
  have xValid : x.Valid := by simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using coordinate r 0 (by decide)
  have yValid : y.Valid := coordinate r 48 (by decide)
  have zValid : z.Valid := coordinate r 96 (by decide)
  have sourceAway q (h : (literalArea base).Contains q) (wrote : x.Contains q) : False := by
    have belongs : (slice (output s) 0 48).Contains q := by simpa [slice, output, copiedRegion, x, p] using wrote
    exact r.separated q (.inr (slice_inside _ 0 48 r.outputValid (by change 0 + 48 ≤ 144; decide) (by decide) q belongs)) (.inl (.inr h))
  have xy q (hx : x.Contains q) (hy : y.Contains q) : False := by
    have xh : (slice (output s) 0 48).Contains q := by simpa [slice, output, copiedRegion, x, p] using hx
    exact slices_disjoint (output s) 0 48 48 48 r.outputValid (by decide) (by change 48 + 48 ≤ 144; decide) (by decide) (by decide) q ⟨xh, hy⟩
  have xz q (hx : x.Contains q) (hz : z.Contains q) : False := by
    have xh : (slice (output s) 0 48).Contains q := by simpa [slice, output, copiedRegion, x, p] using hx
    exact slices_disjoint (output s) 0 48 96 48 r.outputValid (by decide) (by change 96 + 48 ≤ 144; decide) (by decide) (by decide) q ⟨xh, hz⟩
  have yz q (hy : y.Contains q) (hz : z.Contains q) : False :=
    slices_disjoint (output s) 48 48 96 48 r.outputValid (by decide) (by change 96 + 48 ≤ 144; decide) (by decide) (by decide) q ⟨hy,hz⟩
  have values := infinity_stored_values m src p (p + 48#64) (p + 96#64) r.literalValid
    xValid yValid zValid xValid yValid sourceAway xy xz yz
  exact point_eq _ p (values.1.trans one) (values.2.1.trans one) values.2.2

theorem infinity_plan {base : Addr} {s t : CPU} (r : Resources base s)
    (ready : Ready r t) (pc : t.pc = base + 108#64) (dst : t.reg 18#5 = s.reg 11#5)
    (literal : (readWords t.mem (oneBase base)).bytes = nativeOne) :
    ∃ u, Plan base (scopeAt base s) t (infinityTrace base (s.reg 11#5)) u ∧
      u.pc = base + 198#64 ∧ u.reg 10#5 = 0#64 ∧ Stable t u ∧
      readPoint u.mem (s.reg 11#5) = infinityPoint ∧
      ∀ p, ¬(output s).Contains p → u.mem.cells p = t.mem.cells p := by
  let x := run (copySetup false) t
  have xd := copy_ready base false t pc
  have sx := init_copy_plan ready false pc
  have xptr : x.reg 30#5 = s.reg 11#5 + BitVec.ofNat 64 0 := by
    change x.reg 30#5 = _
    rw [xd.2.2.1, dst]
    rfl
  let a := repetitions copyIteration 6 x
  obtain ⟨lx, ax, _, memX⟩ := copy_prefix (ready.planned sx) false xd.1 xd.2.1 xptr
    (by decide) (by decide) xd.2.2.2.1 6 (by decide)
  have aPC : a.pc = base + 142#64 := by
    change a.pc = _
    rw [ax.pc, xd.1]
    simp [copyLoopOffset, BitVec.add_assoc]
  have aStable := xd.2.2.2.2.1.trans ax.stable
  let y := run (copySetup true) a
  have yd := copy_ready base true a aPC
  have sy := init_copy_plan ((ready.planned sx).planned lx) true aPC
  have yptr : y.reg 30#5 = s.reg 11#5 + BitVec.ofNat 64 48 := by
    change y.reg 30#5 = _
    rw [yd.2.2.1, aStable.output, dst]
    rfl
  let b := repetitions copyIteration 6 y
  obtain ⟨ly, byEffect, _, memY⟩ := copy_prefix (((ready.planned sx).planned lx).planned sy) true
    yd.1 yd.2.1 yptr (by decide) (by decide) yd.2.2.2.1 6 (by decide)
  have bPC : b.pc = base + 178#64 := by
    change b.pc = _
    rw [byEffect.pc, yd.1]
    simp [copyLoopOffset, BitVec.add_assoc]
  have bStable := (aStable.trans yd.2.2.2.2.1).trans byEffect.stable
  let z := run zeroSetup b
  have zd := zero_ready base b bPC
  have sz := init_zero_plan ((((ready.planned sx).planned lx).planned sy).planned ly) bPC
  have zptr : z.reg 30#5 = s.reg 11#5 + BitVec.ofNat 64 96 := by
    change z.reg 30#5 = _
    rw [zd.2.1, bStable.output, dst]
  let c := repetitions zeroIteration 6 z
  obtain ⟨lz, cz, memZ⟩ := zero_prefix (((((ready.planned sx).planned lx).planned sy).planned ly).planned sz)
    zd.1 zptr (by decide) (by decide) zd.2.2.1 6 (by decide)
  have cPC : c.pc = base + 196#64 := by
    change c.pc = _
    rw [cz.pc, zd.1]
    simp [BitVec.add_assoc]
  have done := success_plan ((((((ready.planned sx).planned lx).planned sy).planned ly).planned sz).planned lz) cPC
  have finished := success_effect c
  let out := success.step c
  have xdest : x.reg 30#5 = s.reg 11#5 := by rw [xptr]; simp
  have model :
      out.mem = writeWords (copyWords (copyWords t.mem (s.reg 11#5) (oneBase base) 6)
        (s.reg 11#5 + 48#64) (oneBase base) 6) (s.reg 11#5 + 96#64) (fun _ => 0#64) 6 := by
    change a.mem = _ at memX
    change b.mem = _ at memY
    change c.mem = _ at memZ
    rw [finished.2.2.2, memZ, zd.2.2.2.2, zptr, memY, yd.2.2.2.2.2, yptr, memX, xd.2.2.2.2.2, xdest]
    rfl
  refine ⟨out, ?_, ?_, finished.2.1, ((bStable.trans zd.2.2.2.1).trans cz.stable).trans finished.2.2.1, ?_, ?_⟩
  · rw [xdest] at lx
    rw [yptr] at ly
    rw [zptr] at lz
    simpa only [infinityTrace, List.append_assoc, BitVec.ofNat_eq_ofNat] using
      (((((sx.append lx).append sy).append ly).append sz).append lz).append done
  · rw [finished.1, cPC, BitVec.add_assoc]
    rfl
  · rw [model]
    exact point_stored r t.mem literal
  · intro p off
    have away (d : Nat) (fits : d+48 ≤ 144) (h : (copiedRegion (s.reg 11#5 + BitVec.ofNat 64 d) 6).Contains p) : False :=
      off (slice_inside _ d 48 r.outputValid fits (by decide) p h)
    have d0 := caller_outside_delta _ (coordinate r 0 (by decide)) p (away 0 (by decide))
    have d1 := caller_outside_delta _ (coordinate r 48 (by decide)) p (away 48 (by decide))
    have d2 := caller_outside_delta _ (coordinate r 96 (by decide)) p (away 96 (by decide))
    rw [model]
    exact (writeWords_outside _ _ _ _ p d2).trans
      ((writeWords_outside _ _ _ _ p d1).trans (writeWords_outside _ _ _ _ p (by simpa using d0)))

end Crypto.KzgValidateG1.RISCV64
