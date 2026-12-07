import Proofs.Ed25519PublicKey.X86PublicPointAdmission
import Proofs.Ed25519PublicKey.X86CallerPointDispatch

namespace Crypto.Ed25519.PublicKey.X86_64

set_option maxRecDepth 8192 in
theorem publicPoint_fromMemory {windows base auth s} (mem : PublicPointMemory windows base auth s)
    (top : PublicKeyEntryMemory base auth s) (dispatch : CallerPointDispatch windows base auth s) :
    PointMulCallerMemory windows base auth (publicMultiplyEntry windows s) :=
  publicPoint_fromLinkedImages mem top (mem.images.follow dispatch.path) dispatch.pc dispatch.live dispatch.stack
    dispatch.scalar dispatch.output dispatch.table dispatch.returnPC

end Crypto.Ed25519.PublicKey.X86_64
