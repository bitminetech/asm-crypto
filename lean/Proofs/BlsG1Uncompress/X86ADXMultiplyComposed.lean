import Proofs.BlsG1Uncompress.X86ADXMultiplySetup

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ChaCha20.X86_64 (execute)

structure ADXMultiplySetup (base : Val) (site : ADXMultiplySite) (s : Cpu) (outer : Authority)
    (child : Crypto.BlsFpMul.X86_64.ADX.Invocation (adxMultiplyAt base)) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 site.argsOffset
  image : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.ADX.x86Instructions base s
  live : s.ms = none
  first : PermittedAccesses outer s site.arg1 []
  second : PermittedAccesses outer (step site.arg1 s) site.arg2 []
  third : PermittedAccesses outer (step site.arg2 (step site.arg1 s)) site.arg3 []
  call : PermittedAccesses outer (execute site.args s) site.call
    [⟨true, (execute site.args s).regs.get .rsp - 8#64, 8⟩]
  entry : child.cpu = adxMultiplyEntryState site s

/-- Two wrapper argument setups, call edges and ADX child paths execute with
    identical observations and retain both native arithmetic results. -/
theorem paired_adx_multiply_from_setup {base : Val} {s t : Cpu} (site : ADXMultiplySite)
    (left right : Crypto.BlsFpMul.X86_64.ADX.Invocation (adxMultiplyAt base))
    {outerS outerT : Authority} {scopeS scopeT : BorrowScope} {codeS codeT : Val → Prop}
    (authS : left.authority = parserAuthority outerS scopeS codeS)
    (authT : right.authority = parserAuthority outerT scopeT codeT)
    (setupS : ADXMultiplySetup base site s outerS left) (setupT : ADXMultiplySetup base site t outerT right)
    (sameStack : s.regs.get .rsp = t.regs.get .rsp)
    (same : Crypto.BlsFpMul.X86_64.ADX.PublicPointers left.cpu right.cpu) :
    ∃ events, LinkedReplay (adxParserFamily base) outerS s events (execute Crypto.BlsFpMul.X86_64.ADX.stagedCode left.cpu) ∧
      LinkedReplay (adxParserFamily base) outerT t events (execute Crypto.BlsFpMul.X86_64.ADX.stagedCode right.cpu) ∧
      ∃ ansS ansT, Crypto.BlsFpMul.X86_64.ADX.NativeResult left.cpu (execute Crypto.BlsFpMul.X86_64.ADX.stagedCode left.cpu) ansS ∧
        Crypto.BlsFpMul.X86_64.ADX.NativeResult right.cpu (execute Crypto.BlsFpMul.X86_64.ADX.stagedCode right.cpu) ansT := by
  let u := execute site.args s
  let v := execute site.args t
  have prepS := adx_multiply_arguments_prepared s site setupS.live
  have prepT := adx_multiply_arguments_prepared t site setupT.live
  change ProductPrepared s u _ _ _ _ at prepS
  change ProductPrepared t v _ _ _ _ at prepT
  have pcU : u.rip = base + BitVec.ofNat 64 site.offset := by
    rw [prepS.pc, setupS.pc, BitVec.add_assoc]; cases site <;> rfl
  have pcV : v.rip = base + BitVec.ofNat 64 site.offset := by
    rw [prepT.pc, setupT.pc, BitVec.add_assoc]; cases site <;> rfl
  have imageU : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.ADX.x86Instructions base u := by
    simpa only [Crypto.X86_64.FieldReplay.loaded, prepS.memory] using setupS.image
  have imageV : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.ADX.x86Instructions base v := by
    simpa only [Crypto.X86_64.FieldReplay.loaded, prepT.memory] using setupT.image
  have sameUV : u.regs.get .rsp = v.regs.get .rsp := prepS.stack.trans (sameStack.trans prepT.stack.symm)
  have entryU : left.cpu = step site.call u := setupS.entry
  have entryV : right.cpu = step site.call v := setupT.entry
  obtain ⟨events, runS, runT, ansS, ansT, resultS, resultT⟩ :=
    paired_adx_multiply_call site left right authS authT pcU pcV imageU imageV prepS.live prepT.live setupS.call setupT.call entryU entryV sameUV same
  have argsS := adx_multiply_args_replay s site setupS.pc setupS.image setupS.live setupS.first setupS.second setupS.third
  have argsT := adx_multiply_args_replay t site setupT.pc setupT.image setupT.live setupT.first setupT.second setupT.third
  have samePc : s.rip = t.rip := setupS.pc.trans setupT.pc.symm
  rw [← samePc] at argsT
  exact ⟨_, (wrapper_adx_parser_family argsS).append runS, (wrapper_adx_parser_family argsT).append runT,
    ansS, ansT, resultS, resultT⟩

end Crypto.BlsG1Uncompress.X86_64
