import Proofs.KzgVerifyBlobKzgProof.Annotate
import Proofs.KzgVerifyBlobKzgProof.X86ParseBack
import Proofs.X86_64.Memory64

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages

open X86
open Crypto.X86_64 (byteView read64_write64 byteView_read64 MemoryEffect)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)

theorem write_annotation {l : Layout} {v : Input} (w : Workspace l v) (m : Mem) (amount : Val) :
    Annotated l (byteView m) (byteView (m.writeSize .q l.temp.base amount)) amount := by
  refine ⟨byte_retained _ _,?_,?_⟩
  · rw [← byteView_read64,read64_write64]
  · intro p outside
    have same : (m.writeSize .q l.temp.base amount).read p = m.read p := by
      apply (MemoryEffect.write .q l.temp.base amount).frame
      rintro ⟨i,hi,rfl⟩
      exact outside (caller_region_contains_offset _ w.temp _
        (Nat.lt_trans (show i < 8 from hi) (by change 8 < 393216;decide)))
    change some (none,(m.writeSize .q l.temp.base amount).read p) = some (none,m.read p)
    rw [same]

#print axioms write_annotation

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
