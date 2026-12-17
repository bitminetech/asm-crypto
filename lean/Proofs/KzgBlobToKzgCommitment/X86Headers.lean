import Proofs.KzgFrPow.X86InitialMemory
import Proofs.KzgBlobToKzgCommitment.Headers
import Proofs.KzgBlobToKzgCommitment.X86Arguments

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Crypto.Kzg.BlobToKzgCommitment.X86_64
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.ARM64.Imported (caller_region_contains_offset)

open X86
open Crypto.X86_64 (byteView read64_write64 byteView_read64 MemoryEffect)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
variable {b : Buffers}
def writeHeaders (b : Buffers) (m : Mem) :=
  (m.writeSize .q b.length.base 4096#64).writeSize .q b.arena.base 168232#64

theorem outside_arena (valid : b.Ready) (m : Mem) (p : Address) (off : ¬b.arena.Contains p) :
    (writeHeaders b m).read p = (m.writeSize .q b.length.base 4096#64).read p := by
  apply (MemoryEffect.write .q b.arena.base 168232#64).frame
  rintro ⟨i,hi,rfl⟩
  exact off (caller_region_contains_offset _ valid.arena_valid _
    (Nat.lt_trans (show i < 8 from hi) (by change 8 < 168232;decide)))

theorem writeHeaders_outside (valid : b.Ready) (m : Mem) (p : Address)
    (len : ¬b.length.Contains p) (off : ¬b.arena.Contains p) :
    (writeHeaders b m).read p = m.read p := by
  rw [outside_arena valid m p off]
  apply (MemoryEffect.write .q b.length.base 4096#64).frame
  rintro ⟨i,hi,rfl⟩
  exact len (caller_region_contains_offset _ valid.length_valid _ hi)

theorem prepared (valid : b.Ready) (m : Mem) :
    Prepared b (byteView m) (byteView (writeHeaders b m)) := by
  refine ⟨?_,?_,?_⟩
  · have eq := read64_write64 m b.length.base 4096#64
    rw [byteView_read64] at eq
    refine Eq.trans ?_ eq
    apply read64_eq_of_cells
    intro i
    exact same_cell_of_read (outside_arena valid m _ (fun hit => valid.length_arena _
      ⟨caller_region_contains_offset _ valid.length_valid _ i.isLt,hit⟩))
  · rw [← byteView_read64]
    exact read64_write64 _ _ _
  · intro p hit
    exact same_cell_of_read (writeHeaders_outside valid m p (fun x => valid.poly_length p ⟨hit,x⟩)
      (fun x => valid.poly_arena p ⟨hit,x⟩))

theorem header_eq {b : Buffers} (u : Cpu)
    (poly : u.regs.get .r14 = b.poly.base) :
    headerMem u = writeHeaders b u.mem := by
  simp only [headerMem,writeHeaders,poly,Buffers.poly,Buffers.scratch,Buffers.length,Buffers.arena,
    regionSlice,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.BlobToKzgCommitment.X86_64
