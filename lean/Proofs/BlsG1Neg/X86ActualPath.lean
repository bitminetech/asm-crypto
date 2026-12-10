import Proofs.BlsG1Neg.X86ActualGrants

namespace Crypto.BlsG1Neg.X86Profiles
open X86 Crypto.Baseline
open Crypto.X86_64 (Event platformState)
open Crypto.X86_64.FieldReplay (Replay)
open Crypto.ChaCha20.X86_64 (execute)

structure Path {accelerated : Bool} {base : Val} (c : Invocation accelerated base)
    (a b d : List Event) : Prop where
  enter : Replay wrapperDecoder (image accelerated) base c.authority c.cpu beforeCall a (prepared c.cpu)
  child : Crypto.BlsFpNeg.X86_64.Standard.ActualRules.Replay
    Crypto.BlsFpNeg.StandardImage.x86Instructions (childBase accelerated base) c.authority
    (called accelerated c.cpu) Crypto.BlsFpNeg.X86_64.Standard.fullCode b (afterFp accelerated c.cpu)
  finish : Replay wrapperDecoder (image accelerated) base c.authority (afterFp accelerated c.cpu) afterCall d (complete accelerated c.cpu)
  actual : LinkedReplay accelerated base c.authority c.cpu
    (a ++ [((prepared c.cpu).rip, callInstr accelerated, [⟨true, (prepared c.cpu).regs.get .rsp - 8#64, 8⟩])] ++ b ++ d)
    (complete accelerated c.cpu)

set_option maxRecDepth 8192 in
theorem Invocation.nativePath {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    ∃ a b d, Path c a b d := by
  have pc : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have live : (execute beforeCall c.cpu).ms = none := by
    rw [prefix_effect c.cpu c.live]
    exact (prefix_public c.cpu c.live).2.2.2.2
  obtain ⟨a, entered⟩ := wrapper_replay (prefix_checked accelerated) pc c.wrapperLoaded c.wrapperRights c.prefixGrants live
  rw [prefix_effect c.cpu c.live] at entered
  have front := Replay.linked (r := .wrapper) entered
  have code := front.keeps_code c.wrapperRights c.wrapperLoaded
  have direct := c.callReplay code
  have prior := front.append direct
  have childCode := prior.keeps_code c.childRights c.childLoaded
  obtain ⟨b, child⟩ := c.childReplay childCode
  have childLinked := Replay.linked (r := .callee) child
  have wrapperCode := childLinked.keeps_code c.wrapperRights (prior.keeps_code c.wrapperRights c.wrapperLoaded)
  have done : (execute afterCall (afterFp accelerated c.cpu)).ms = none := c.serialReturn.2.2.2.1
  have resume : (afterFp accelerated c.cpu).rip = base + BitVec.ofNat 64 291 := c.childSerial.2.2.1
  obtain ⟨d, last⟩ := wrapper_replay (suffix_checked accelerated) resume wrapperCode c.wrapperRights c.suffixGrants done
  exact ⟨a, b, d, entered, child, last, (prior.append childLinked).append (Replay.linked (r := .wrapper) last)⟩

theorem Invocation.serialPlatform {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    platformState (complete accelerated c.cpu) = platformState c.cpu := by
  obtain ⟨_, _, _, path⟩ := c.nativePath
  exact path.actual.keeps_platform

#print axioms Invocation.nativePath
#print axioms Invocation.serialPlatform
end Crypto.BlsG1Neg.X86Profiles
