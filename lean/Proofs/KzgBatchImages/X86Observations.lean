import Proofs.HMACSHA256.X86Ranges

namespace Crypto.Kzg.BatchImages.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)

/-- One trace entry per instruction, with the next address computed from
the decoded width. The final instruction of a check may be a branch. -/
def record : Val → List Instr → List (List DataAccess) → List Event
  | pc, i :: ops, row :: rows => (pc, i, row) :: record (pc + BitVec.ofNat 64 i.len) ops rows
  | _, _, _ => []

def rd (p : Val) : DataAccess := ⟨false, p, 8⟩

end Crypto.Kzg.BatchImages.X86_64
