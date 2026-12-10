import Proofs.BlsG1Mul.ARMStandardInitGrants
import Proofs.BlsG1Mul.ARMInitTrace
set_option autoImplicit false
set_option maxRecDepth 16000
namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.HMACSHA256.ARM64 (decodedEvents)
theorem init_public {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (gs : InitGrants s) (gt : InitGrants t) : decodedEvents initCode s = decodedEvents initCode t := by
  have xS := one_frame s 0xc9c4#64 144 gs.first
  have xT := one_frame t 0xc9c4#64 144 gt.first
  have xPC : (initX s).pc = (initX t).pc := xS.2.2.trans ((congrArg (·+36#64) pc).trans xT.2.2.symm)
  have xSP : (initX s).sp = (initX t).sp := xS.1.trans (stack.trans xT.1.symm)
  have yS := one_frame (initX s) 0xc9a0#64 192 gs.second
  have yT := one_frame (initX t) 0xc9a0#64 192 gt.second
  have yPC : (initY s).pc = (initY t).pc := yS.2.2.trans ((congrArg (·+36#64) xPC).trans yT.2.2.symm)
  have ySP : (initY s).sp = (initY t).sp := yS.1.trans (xSP.trans yT.1.symm)
  have first := one_public 0xc9c4#64 144 pc stack gs.first gt.first
  have second := one_public 0xc9a0#64 192 xPC xSP gs.second gt.second
  have third := zero_public 240 yPC ySP gs.zeros gt.zeros
  unfold initCode
  repeat rw [Crypto.HMACSHA256.ARM64.decodedEvents_append]
  change (decodedEvents (oneCode 0xc9c4#64 144) s ++ decodedEvents (oneCode 0xc9a0#64 192) (initX s)) ++
      decodedEvents (zeroCode 240) (initY s) =
    (decodedEvents (oneCode 0xc9c4#64 144) t ++ decodedEvents (oneCode 0xc9a0#64 192) (initX t)) ++
      decodedEvents (zeroCode 240) (initY t)
  rw [first,second,third]
#print axioms init_public
end Crypto.BlsG1Mul.ARM64.Standard
