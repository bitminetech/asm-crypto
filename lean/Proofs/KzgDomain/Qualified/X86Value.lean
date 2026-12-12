import Proofs.KzgDomain.Qualified.X86Finish
import Proofs.KzgDomain.Qualified.ARMValue

set_option autoImplicit false

namespace Crypto.Kzg.Domain.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.KzgBitReversal (Index address entries reversed address_in_arena)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

private theorem read_limbs_byte_view (m : Mem) (p : Val) :
    readLimbs m p = Crypto.P256.ModAdd.ARM64.readLimbs (byteView m) p := by
  simp only [readLimbs, Crypto.P256.ModAdd.ARM64.readLimbs]

theorem permuted_value {profile : Profile} {base : Val} {s mid entry swapped out : Cpu} {c : Invocation profile base s} {env : Environment c}
    {firstObs rootObs secondObs revObs finishObs : List Event} {m : Mem}
    (root : RootsRun c env firstObs.length m rootObs mid)
    (second : SecondCall (mid := mid) c env (firstObs.length + rootObs.length) secondObs entry)
    (bit : ReversalRun c second.ready env (firstObs.length + rootObs.length + secondObs.length) revObs swapped)
    (finish : FinishRun (reversed := swapped) c env
      (firstObs.length + rootObs.length + secondObs.length + revObs.length) finishObs out)
    (i : Index 12) (j : Fin 32) :
    UInt8.ofBitVec (out.mem.read (address (s.regs.get .rdi) i j)) =
      (reference[i.val]'(by rw [reference_size]; exact i.isLt))[j.val] := by
  let dest := s.regs.get .rdi
  let p := address dest i j
  let q := address dest (reversed 12 i) j
  have pIn : (table s).Contains p := address_in_arena (base := dest) (bits := 12) (stride := 32) c.tableValid i j
  have qIn : (table s).Contains q := address_in_arena (base := dest) (bits := 12) (stride := 32) c.tableValid (reversed 12 i) j
  have carried := finish.cells p (.inr (.inr pIn))
  have swappedByte := Crypto.Kzg.Domain.Qualified.ARM64.permutation_pointwise bit.result.values i j
  change swapped.mem.read (address (entry.regs.get .rdi) i j) =
    entry.mem.read (address (entry.regs.get .rdi) (reversed 12 i) j) at swappedByte
  rw [second.ready.dest] at swappedByte
  have qChild : ¬(childLink s).Contains q := fun h => c.frameTable q ⟨c.link_in_frame q h, qIn⟩
  have source := second.stable q (.inr (.inr qIn)) qChild
  have equality : out.mem.read p = mid.mem.read q :=
    carried.trans (swappedByte.trans source)
  rw [equality, reference_at]
  change UInt8.ofBitVec ((byteView mid.mem).read8 q) = _
  rw [Crypto.Kzg.Domain.Qualified.ARM64.read_entry, ← read_limbs_byte_view]
  have norm := Crypto.Kzg.RootsOfUnity.prefix_reference root.result.written (reversed 12 i)
  rw [c.root_entry_rsi] at norm
  have byte := congrArg (fun word : Vector UInt8 32 => word[j.val]) norm
  exact byte

end Crypto.Kzg.Domain.Qualified.X86_64
