import Proofs.BlsG1Uncompress.X86CallerSqrt

set_option maxRecDepth 24000
set_option maxHeartbeats 800000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpSqrt.X86_64.Standard
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulus)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)

theorem caller_sqrt_input {fast : Bool} {base : Val} {rights : Authority} {s t entry : Cpu}
    (res : CallerResources fast base rights s) (f : CallerAddFacts base s t)
    (e : AfterCubeEdge .sqrt base t entry) : inputValue entry = callerRhs (callerX s) := by
  have regions := caller_sqrt_regions f.stack e
  have link : Region.mk (t.regs.get .rsp - 8#64) 8 = regionSlice (callerFrame s) 1096 8 := by
    rw [← e.stack]; exact regions.2.2.1
  have valid := caller_frame_valid res
  have same : readLimbs entry.mem (inputArea entry).base = readLimbs t.mem (inputArea entry).base := by
    apply limbs_agree
    · have h : Region.mk (inputArea entry).base 48 = inputArea entry := rfl
      rw [h, regions.1]
      exact regionSlice_valid _ _ _ valid (by change _ ≤ 1368; decide)
    · intro p held
      rw [e.memory]
      apply write_link_frame
      · rw [link]; exact regionSlice_valid _ _ _ valid (by change _ ≤ 1368; decide)
      · intro hit
        rw [link] at hit
        change (inputArea entry).Contains p at held
        rw [regions.1] at held
        exact regionSlices_disjoint _ 1096 8 1248 48 valid (by decide) (by change _ ≤ 1368; decide) p ⟨hit, held⟩
  unfold inputValue
  rw [same, show (inputArea entry).base = t.regs.get .rsp + 144#64 from e.left, f.rhs]

def callerRoot (s : Cpu) : Option Nat := Crypto.BlsFpSqrt.reference (callerRhs (callerX s))

structure CallerRootFacts (base : Val) (s out : Cpu) : Prop where
  pc : out.rip = base + 0x1f4#64
  stack : out.regs.get .rsp = s.regs.get .rsp - 264#64
  live : out.ms = none
  checkpoint : BeforeOutput s out
  retained : (readLimbs out.mem (out.regs.get .rsp)).value = callerX s
  value : ∀ n, callerRoot s = some n → (readLimbs out.mem (out.regs.get .rsp + 48#64)).value = n
  status : out.regs.get .rax = BitVec.ofNat 64 (Crypto.BlsFpSqrt.status (callerRoot s))

private theorem caller_sqrt_result {fast : Bool} {base : Val} {rights : Authority} {s t out : Cpu}
    (res : CallerResources fast base rights s) (f : CallerAddFacts base s t)
    {call : Invocation fast (afterCubeTarget base .sqrt)} (e : AfterCubeEdge .sqrt base t call.cpu)
    (value : inputValue call.cpu = callerRhs (callerX s))
    (result : SerialResult call out) : CallerRootFacts base s out := by
  have regions := caller_sqrt_regions f.stack e
  have valid := caller_frame_valid res
  have link : Region.mk (t.regs.get .rsp - 8#64) 8 = regionSlice (callerFrame s) 1096 8 := by
    rw [← e.stack]; exact regions.2.2.1
  have xs : Region.mk (t.regs.get .rsp) 48 = regionSlice (callerFrame s) 1104 48 := by
    rw [f.stack, regionSlice]
    congr 1
    change s.regs.get .rsp - 264#64 = s.regs.get .rsp - 1368#64 + 1104#64
    bv_omega
  have xkept : readLimbs out.mem (t.regs.get .rsp) = readLimbs t.mem (t.regs.get .rsp) := by
    apply limbs_agree
    · rw [xs]; exact regionSlice_valid _ _ _ valid (by change _ ≤ 1368; decide)
    · intro p held
      rw [xs] at held
      have apart (offset n : Nat) (ordered : offset + n ≤ 1104) :
          ¬(regionSlice (callerFrame s) offset n).Contains p := by
        intro hit
        exact regionSlices_disjoint _ offset n 1104 48 valid ordered (by change _ ≤ 1368; decide) p ⟨hit, held⟩
      have frameOutside : ¬(frame call.cpu).Contains p := by
        rw [regions.2.2.2]
        exact apart 0 1096 (by decide)
      have outputOutside : ¬(outputArea call.cpu).Contains p := by
        rw [regions.2.1]
        intro hit
        exact regionSlices_disjoint _ 1104 48 1152 48 valid
          (by decide) (by change _ ≤ 1368; decide) p ⟨held, hit⟩
      rw [result.frame p frameOutside outputOutside, e.memory]
      apply write_link_frame
      · rw [link]; exact regionSlice_valid _ _ _ valid (by change _ ≤ 1368; decide)
      · rw [link]; exact apart 1096 8 (by decide)
  have outStack : out.regs.get .rsp = t.regs.get .rsp := by
    rw [result.stack, e.stack]
    bv_omega
  refine ⟨?_, outStack.trans f.stack, result.live, ?_, ?_, ?_, ?_⟩
  · rw [result.pc, e.stack, e.memory, Crypto.X86_64.read64_write64]; rfl
  · refine f.checkpoint.advance ((result.preserved 1).trans e.rbp) ((result.preserved 2).trans e.r12) ?_
    intro p safe
    have scratch : ¬(frame call.cpu).Contains p := by
      rw [regions.2.2.2]
      exact fun hit => safe (caller_local_slice res 0 1096 (by decide) p hit)
    have output : ¬(outputArea call.cpu).Contains p := by
      rw [regions.2.1]
      exact fun hit => safe (caller_local_slice res 1152 48 (by decide) p hit)
    rw [result.frame p scratch output, e.memory]
    exact caller_local_link res f.stack _ _ p safe
  · rw [outStack, xkept, f.retained]
  · intro n eq
    rw [outStack, ← show (outputArea call.cpu).base = t.regs.get .rsp + 48#64 from e.right]
    exact result.value n (by rw [value]; exact eq)
  · rw [result.code, value]; rfl

theorem caller_root_paired {fast : Bool} {base : Val} {rightsA rightsB : Authority} {a b : Cpu}
    (left : CallerResources fast base rightsA a) (right : CallerResources fast base rightsB b)
    (stackEq : a.regs.get .rsp = b.regs.get .rsp) (inputEq : a.regs.get .rdi = b.regs.get .rdi)
    (header : a.mem.readSize .b (a.regs.get .rdi) = b.mem.readSize .b (b.regs.get .rdi))
    (encoded : callerEncoded a = callerEncoded b)
    (compressed : (callerHeaderState a).regs.get .r12 &&& 128#64 ≠ 0#64)
    (finite : (callerHeaderState a).regs.get .r12 &&& 64#64 = 0#64)
    (validA : Crypto.BlsFpFromBytes.inputValue (maskedCallerEncoded a) < modulus) :
    ∃ x y events,
      LinkedReplay (completeFamily fast base) (callerAuthority fast base a rightsA) a events x ∧
      LinkedReplay (completeFamily fast base) (callerAuthority fast base b rightsB) b events y ∧
      CallerRootFacts base a x ∧ CallerRootFacts base b y ∧ events.length ≤ 552502 := by
  obtain ⟨s, t, _, sa, sb, fa, fb, addCount⟩ :=
    caller_rhs_paired left right stackEq inputEq header encoded compressed finite validA
  have canonicalTarget := caller_sqrt_target left .sqrt 0 (by cases fast <;> decide +kernel)
  change canonical (afterCubeTarget base .sqrt + 0#64) = true at canonicalTarget
  rw [BitVec.add_zero] at canonicalTarget
  obtain ⟨head, pa, pb, ea, eb, setupCount⟩ :=
    caller_after_setup .sqrt left right sa sb fa.pc fb.pc fa.live fb.live fa.stack fb.stack stackEq canonicalTarget
  have va := caller_sqrt_input left fa ea
  have vb := caller_sqrt_input right fb eb
  have goodA : inputValue (AfterCubeSite.sqrt.enter s) < modulus := va.symm ▸ Nat.mod_lt _ Crypto.BlsFpNeg.modulus_positive
  have goodB : inputValue (AfterCubeSite.sqrt.enter t) < modulus := vb.symm ▸ Nat.mod_lt _ Crypto.BlsFpNeg.modulus_positive
  let ca := callerSqrt left fa.stack ea pa goodA
  let cb := callerSqrt right fb.stack eb pb goodB
  have cpuA : ca.cpu = AfterCubeSite.sqrt.enter s := rfl
  have cpuB : cb.cpu = AfterCubeSite.sqrt.enter t := rfl
  have sameSp : s.regs.get .rsp = t.regs.get .rsp := by rw [fa.stack, fb.stack, stackEq]
  have sameX : callerX a = callerX b := by unfold callerX maskedCallerEncoded; rw [encoded]
  have same : SamePublic ca cb := by
    constructor
    · rw [cpuA, cpuB, ea.stack, eb.stack, sameSp]
    · change ca.cpu.regs.get .rdi = cb.cpu.regs.get .rdi
      rw [cpuA, cpuB, ea.left, eb.left, sameSp]
    · change ca.cpu.regs.get .rsi = cb.cpu.regs.get .rsi
      rw [cpuA, cpuB, ea.right, eb.right]
      unfold AfterCubeSite.rightAddress
      rw [sameSp]
    · rw [cpuA, cpuB, ea.stack, eb.stack, ea.memory, eb.memory]
      simp only [Crypto.X86_64.read64_write64]
    · unfold accepted
      rw [cpuA, cpuB, va, vb, sameX]
  obtain ⟨x, y, tail, sqrtCount, ra, rb, xa, xb⟩ := paired_sqrt_child same
  have liftA : LinkedReplay (sqrtFamily fast base) (callerAuthority fast base a rightsA) ca.cpu tail x :=
    ra.weakenPermissions (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1)
  have liftB : LinkedReplay (sqrtFamily fast base) (callerAuthority fast base b rightsB) cb.cpu tail y :=
    rb.weakenPermissions (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1)
  have inputA : inputValue ca.cpu = callerRhs (callerX a) := cpuA ▸ va
  have inputB : inputValue cb.cpu = callerRhs (callerX b) := cpuB ▸ vb
  have faOut : CallerRootFacts base a x :=
    caller_sqrt_result (call := ca) left fa (cpuA ▸ ea) inputA xa
  have fbOut : CallerRootFacts base b y :=
    caller_sqrt_result (call := cb) right fb (cpuB ▸ eb) inputB xb
  rw [cpuA] at liftA
  rw [cpuB] at liftB
  exact ⟨x, y, _, pa.append (liftA.sumLeft _), pb.append (liftB.sumLeft _), faOut, fbOut, by
    simp only [List.length_append]
    change tail.length ≤ 512000 at sqrtCount
    omega⟩

end Crypto.BlsG1Uncompress.X86_64

