import Proofs.KzgValidateG1.X86SerialFinite

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

namespace Crypto.KzgValidateG1.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Uncompress.X86_64 (callerEncoded callerPoint tailScan scan_observations_equal)
open Crypto.BlsKeyValidatePoint.X86_64 (SamePublic)
open Crypto.HMACSHA256.X86_64 (frame_saved_memory frame_saved_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (observations)
open Crypto.BlsG1Uncompress.X86_64 (wrapper_observations_length)

def instructionBound (adx : Bool) : Nat := BlsKeyValidatePoint.X86_64.instructionBound adx + 70

private theorem front_same {base : Val} {a b x y : Cpu}
    (fa : Routed base a x) (fb : Routed base b y) (same : SamePublic a b) :
    frontTrace base a = frontTrace base b := by
  unfold frontTrace
  rw [same.stack, same.input]
  by_cases pass : (callerEncoded a)[0] = 192
  · have passB : (callerEncoded b)[0] = 192 := by rw [← same.bytes]; exact pass
    obtain ⟨pcA, ptrA, liveA⟩ := fa.header pass
    obtain ⟨pcB, ptrB, liveB⟩ := fb.header passB
    rw [if_pos pass, if_pos passB, scanTrace, scanTrace,
      scan_observations_equal _ _ (pcA.trans pcB.symm) (ptrA.trans (same.input.trans ptrB.symm)) liveA liveB]
  · have passB : ¬(callerEncoded b)[0] = 192 := by rw [← same.bytes]; exact pass
    rw [if_neg pass, if_neg passB]

private theorem front_length (base : Val) (s : Cpu) : (frontTrace base s).length ≤ 23 := by
  unfold frontTrace
  split
  · simp only [List.length_append, scanTrace, wrapper_observations_length]
    rfl
  · exact of_decide_eq_true rfl

theorem infinity_return {adx base s t u actual}
    (r : Resources adx base s actual) (facts : Routed base s t) (yes : isInfinity (callerEncoded s))
    (front : LinkedReplay (family adx base) (authority adx base s actual) s (frontTrace base s) t)
    (write : LinkedReplay (family adx base) (authority adx base s actual) t (writesTrace t) u)
    (written : Written s t u) (pc : u.rip = base + 242#64) :
    LinkedReplay (family adx base) (authority adx base s actual) s
      ((frontTrace base s ++ writesTrace t) ++ finishTrace base (s.regs.get .rsp) true) (execute finish u) ∧
      Result s (execute finish u) := by
  have joined := front.append write
  have stable p (held : (slots s).Contains p) : u.mem.read p = (Crypto.HMACSHA256.X86_64.pushedMemory s 6).read p := by
    rw [written.frame p (fun hit => r.outputSeparate p ⟨slots_inside r p held, hit⟩), facts.mem]
  obtain ⟨rest, ret⟩ := restore r true joined pc written.stack written.live stable
  have spec : reference (callerEncoded s) = some infinityPoint := by
    rw [reference_infinity (isInfinity_iff.mp yes), infinity_encoding]
  have all := joined.append rest
  refine ⟨all, ⟨ret.abi, all.keeps_platform, ?_, ?_, ?_⟩⟩
  · rw [ret.value, written.status, KzgValidateG1.status, spec]; rfl
  · intro p hit
    rw [spec] at hit
    unfold callerPoint
    rw [ret.memory]
    exact written.result.trans (Option.some.inj hit)
  · intro p outside frames
    exact all.keeps_unwritable p (fun w => w.2.elim outside (by simpa only [spec, reduceCtorEq, false_or] using frames))

private theorem writes_same {base : Val} {s t a b : Cpu}
    (fa : Routed base s a) (fb : Routed base t b) (same : SamePublic s t)
    (yesA : isInfinity (callerEncoded s)) (yesB : isInfinity (callerEncoded t)) :
    writesTrace a = writesTrace b := by
  let x := OneSite.infinityX
  let y := OneSite.infinityY
  have pcA : a.rip = base + BitVec.ofNat 64 x.offset := by rw [fa.pc, if_pos yesA]; rfl
  have pcB : b.rip = base + BitVec.ofNat 64 x.offset := by rw [fb.pc, if_pos yesB]; rfl
  have sameStack := fa.stack.trans ((congrArg (fun sp : Val => sp - 56#64) same.stack).trans fb.stack.symm)
  have sameOut := fa.output.trans (same.output.trans fb.output.symm)
  have na := one_replay_frame x base a fa.live pcA
  have nb := one_replay_frame x base b fb.live pcB
  let c := execute x.code a
  let d := execute x.code b
  have cp : c.rip = base + BitVec.ofNat 64 y.offset := by rw [na.2.2.2, pcA, BitVec.add_assoc]; rfl
  have dp : d.rip = base + BitVec.ofNat 64 y.offset := by rw [nb.2.2.2, pcB, BitVec.add_assoc]; rfl
  have mf := one_replay_frame y base c na.2.2.1 cp
  have nf := one_replay_frame y base d nb.2.2.1 dp
  have ySp : c.regs.get .rsp = d.regs.get .rsp := na.1.trans (sameStack.trans nb.1.symm)
  have yOut : c.regs.get .rbp = d.regs.get .rbp := na.2.1.trans (sameOut.trans nb.2.1.symm)
  have ePC : (execute y.code c).rip = (execute y.code d).rip := by rw [mf.2.2.2, nf.2.2.2, cp, dp]
  have eOut : (execute y.code c).regs.get .rbp = (execute y.code d).regs.get .rbp := mf.2.1.trans (yOut.trans nf.2.1.symm)
  change observations x.code a ++ observations y.code c ++ observations infinitySuffix (execute y.code c) =
    observations x.code b ++ observations y.code d ++ observations infinitySuffix (execute y.code d)
  rw [one_observations_public x base a b pcA pcB fa.live fb.live sameStack sameOut,
    one_observations_public y base c d cp dp na.2.2.1 nb.2.2.1 ySp yOut,
    zero_suffix_observations _ _ mf.2.2.1 nf.2.2.1 ePC eOut]

theorem paired_serial {adx base a b actualA actualB} (left : Resources adx base a actualA)
    (right : Resources adx base b actualB) (same : SamePublic a b) :
    ∃ events u v, LinkedReplay (family adx base) (authority adx base a actualA) a events u ∧
      LinkedReplay (family adx base) (authority adx base b actualB) b events v ∧
      events.length ≤ instructionBound adx ∧ Result a u ∧ Result b v := by
  obtain ⟨x, xPath, xf⟩ := routed left
  obtain ⟨y, yPath, yf⟩ := routed right
  have equalFront := front_same xf yf same
  have startLen := front_length base a
  by_cases yes : isInfinity (callerEncoded a)
  · have also : isInfinity (callerEncoded b) := same.bytes ▸ yes
    obtain ⟨u, storesA, posA, outA⟩ := infinity_output left xPath xf yes
    obtain ⟨v, storesB, posB, outB⟩ := infinity_output right yPath yf also
    obtain ⟨walkA, resultA⟩ := infinity_return left xf yes xPath storesA outA posA
    obtain ⟨walkB, resultB⟩ := infinity_return right yf also yPath storesB outB posB
    have total : (writesTrace x).length = 43 := by unfold writesTrace; simp only [List.length_append, wrapper_observations_length]; rfl
    refine ⟨_, _, _, walkA, ?_, ?_, resultA, resultB⟩
    · rw [equalFront, writes_same xf yf same yes also, same.stack]
      exact walkB
    · simp only [List.length_append]
      rw [total, show (finishTrace base (a.regs.get .rsp) true).length = 8 from rfl]
      unfold instructionBound BlsKeyValidatePoint.X86_64.instructionBound
      omega
  · have also : ¬isInfinity (callerEncoded b) := same.bytes ▸ yes
    obtain ⟨c, enterA, cf, memA⟩ := route_delegate left xPath xf yes
    obtain ⟨d, enterB, df, memB⟩ := route_delegate right yPath yf also
    have publicChild : SamePublic c d := by
      refine ⟨?_, ?_, ?_, cf.link.trans df.link.symm, ?_⟩
      · rw [cf.stack, df.stack, same.stack]
      · rw [cf.input, df.input, same.input]
      · rw [cf.output, df.output, same.output]
      · rw [child_bytes left cf enterA, child_bytes right df enterB, same.bytes]
    obtain ⟨middle, u, v, walkA, walkB, bound, outA, outB⟩ :=
      BlsKeyValidatePoint.X86_64.paired_serial (admit left cf enterA) (admit right df enterB) publicChild
    obtain ⟨doneA, resultA⟩ := finite_return left yes cf memA enterA walkA outA
    obtain ⟨doneB, resultB⟩ := finite_return right also df memB enterB walkB outB
    refine ⟨_, _, _, doneA, ?_, ?_, resultA, resultB⟩
    · rw [equalFront, same.stack]
      exact doneB
    · simp only [List.length_append]
      rw [show (callTrace base (a.regs.get .rsp)).length = 3 from rfl,
        show (finishTrace base (a.regs.get .rsp) false).length = 8 from rfl]
      unfold instructionBound
      omega

end Crypto.KzgValidateG1.X86_64
