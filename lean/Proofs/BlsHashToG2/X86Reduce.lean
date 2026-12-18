import Proofs.BlsHashToG2.X86Scan
import Proofs.BlsHashToG2.Zero
import Proofs.X86_64.Memory64

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg.ARM64 (readWords)

theorem Scanned.value {s t : Cpu} {l : Layout} (h : Scanned s t)
    (work : s.regs.get .r14 = l.work.base) :
    t.regs.get .rax = zWord (byteView s.mem) l.temp := by
  rw [h.reduced,work,zWord,Layout.temp,BitVec.add_assoc,BitVec.add_assoc]
  simp only [readLimbs,readWords,byteView_read64]
  rfl

#print axioms Scanned.value

end Crypto.BlsHashToG2.X86_64
