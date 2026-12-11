import Proofs.BlsG1Compress.X86ADXAffine

namespace Crypto.BlsG1Compress.X86_64.ADX

local instance AfterAffineADXProfile : Crypto.BlsG1Affine.X86_64.FeatureProfile := ⟨true⟩

set_option maxRecDepth 20000

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_subset)
open Crypto.BlsFpMul.X86_64 (readLimbs)

structure SamePublic (a b : Cpu) : Prop where
  stack : Crypto.BlsG1Compress.X86_64.ADX.stack a = Crypto.BlsG1Compress.X86_64.ADX.stack b
  input : (input a).base = (input b).base
  output : (output a).base = (output b).base
  returnAddress : a.mem.readSize .q (Crypto.BlsG1Compress.X86_64.ADX.stack a) = b.mem.readSize .q (Crypto.BlsG1Compress.X86_64.ADX.stack b)

structure AfterAffine (base : Val) (origin out : Cpu) : Prop where
  cursor : Cursor base origin out 98
  mask : out.regs.get .r12 = (headEnd origin).regs.get .r12
  pointValue : ((readLimbs out.mem (affineX origin).base).value, (readLimbs out.mem (affineY origin).base).value) =
    Crypto.BlsG1Affine.reference (point origin)
  unchanged : ∀ p, ¬(regionSlice (frame origin) 0 1312).Contains p →
    out.mem.read p = (affineEntry origin).mem.read p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
private theorem affine_result {base : Val} (c : Invocation base) {s : Cpu} {events : List Event}
    (run : LinkedReplay (linked base (affineEntry c.cpu)) c.authority c.cpu events (affineEntry c.cpu))
    (result : Crypto.BlsG1Affine.X86_64.SerialResult (affineInvocation c run) s) : AfterAffine base c.cpu s := by
  let t := affineEntry c.cpu
  have en := affine_entered c
  have cur := (head_effect c).1
  obtain ⟨src, dst, stackAt⟩ := affine_args c
  have eq := affineInvocation_cpu c run
  have val := result.value
  have returns := result.returns
  have returnedStack := result.stack
  have regs := result.saved
  have frame := result.frame
  rw [eq] at val returns returnedStack regs frame
  rw [affine_point c (keeps_readonly c run) (congrArg Region.base src)] at val
  have coord0 : (affineX c.cpu).base = t.regs.get .rsi := by
    rw [affine_x_eq, en.second]
    change stack c.cpu - 168#64 = stack (headEnd c.cpu)
    exact cur.stack.symm
  have coord1 : (affineY c.cpu).base = t.regs.get .rsi + 48#64 := by
    rw [affine_y_eq, en.second]
    change stack c.cpu - 168#64 + 48#64 = stack (headEnd c.cpu) + 48#64
    exact congrArg (· + 48#64) cur.stack.symm
  have link : t.mem.readSize .q (stack t) = Callee.affine.resume base := link_read .affine c cur
  refine ⟨⟨?_, ?_, ?_, ?_, result.live⟩, ?_, ?_, ?_⟩
  · rw [returns]
    exact link
  · change s.regs.get .rsp = stack c.cpu - 168#64
    rw [returnedStack, show (affineEntry c.cpu).regs.get .rsp = _ from stackAt]
    bv_omega
  · exact (regs 0).trans (en.input.trans cur.input)
  · exact (regs 1).trans (en.output.trans cur.output)
  · exact (regs 2).trans en.flags
  · rw [coord0, coord1]
    change ((readLimbs s.mem (t.regs.get .rsi + 0#64)).value,
      (readLimbs s.mem (t.regs.get .rsi + 48#64)).value) = _ at val
    simpa only [BitVec.add_zero] using val
  · intro p off
    apply frame p
    · rw [show Crypto.BlsG1Affine.X86_64.frame t = _ from (affine_regions c).1]
      exact fun held => off (regionSlice_subset _ 0 1208 0 1312 (frame_valid c) (by decide) (by decide)
        (by change 1312 ≤ 1384; decide) p held)
    · rw [show Crypto.BlsG1Affine.X86_64.outputArea t = _ from dst]
      exact fun held => off (regionSlice_subset _ 1216 96 0 1312 (frame_valid c) (by decide) (by decide)
        (by change 1312 ≤ 1384; decide) p held)

set_option maxRecDepth 18500 in
set_option maxHeartbeats 6500000 in
theorem affine_pair {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) {headA headB : List Event}
    (firstA : LinkedReplay (linked base (affineEntry a.cpu)) a.authority a.cpu headA (affineEntry a.cpu))
    (firstB : LinkedReplay (linked base (affineEntry b.cpu)) b.authority b.cpu headB (affineEntry b.cpu)) :
    ∃ outA outB events, events.length ≤ Crypto.BlsG1Affine.X86_64.instructionBound ∧
      LinkedReplay (linked base (affineEntry a.cpu)) a.authority a.cpu (headA ++ events) outA ∧
      LinkedReplay (linked base (affineEntry b.cpu)) b.authority b.cpu (headB ++ events) outB ∧
      AfterAffine base a.cpu outA ∧ AfterAffine base b.cpu outB := by
  obtain ⟨inputA, outputA, stackA⟩ := affine_args a
  obtain ⟨inputB, outputB, stackB⟩ := affine_args b
  have shared : Crypto.BlsG1Affine.X86_64.Public (affineEntry a.cpu) (affineEntry b.cpu) := by
    have leftLink := link_read .affine a (head_effect a).1
    have rightLink := link_read .affine b (head_effect b).1
    refine ⟨(congrArg Region.base inputA).trans (same.input.trans (congrArg Region.base inputB).symm), ?_, ?_,
      leftLink.trans rightLink.symm⟩
    · have localOutput : (affineArea a.cpu).base = (affineArea b.cpu).base := by
        simp only [affine_area_eq, same.stack]
      exact (congrArg Region.base outputA).trans (localOutput.trans (congrArg Region.base outputB).symm)
    · exact stackA.trans ((congrArg (· - 176#64) same.stack).trans stackB.symm)
  have agreement : Crypto.BlsG1Affine.X86_64.Public (affineInvocation a firstA).cpu (affineInvocation b firstB).cpu := by
    rw [affineInvocation_cpu, affineInvocation_cpu]
    exact shared
  obtain ⟨outA, outB, events, limit, runA, runB, resultA, resultB⟩ :=
    Crypto.BlsG1Affine.X86_64.paired (affineInvocation a firstA) (affineInvocation b firstB) agreement
  rw [affineInvocation_cpu, affineInvocation_authority] at runA runB
  exact ⟨outA, outB, events, limit, firstA.append (lift_affine runA), firstB.append (lift_affine runB),
    affine_result a firstA resultA, affine_result b firstB resultB⟩

end Crypto.BlsG1Compress.X86_64.ADX
