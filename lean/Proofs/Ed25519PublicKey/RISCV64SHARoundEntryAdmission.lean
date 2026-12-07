import Models.SHA512BlocksImage
import Proofs.Ed25519PublicKey.RISCV64SHARoundFootprint

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64

private abbrev image := Crypto.SHA512Blocks.Image.RISCV64

private def initialHashOps (i : Nat) : Op :=
  Crypto.SHA512Block.RISCV64.scalar (.load .double (workingReg i) 10#5 (wordOffset i))
    (if i < 2 then 2 else 4)

private theorem hashLoads_data (s : CPU) (indices : List Nat) (fit : ∀ i ∈ indices, i < 8) :
    dataEvents (indices.map initialHashOps) s = indices.map fun i => .read (s.reg 10#5 + wordOffset i) .double := by
  induction indices generalizing s with
  | nil => rfl
  | cons i rest ih =>
    have pair : ((initialHashOps i).accesses s).drop 1 = [.read (s.reg 10#5 + wordOffset i) .double] := rfl
    have kept : ((initialHashOps i).step s).reg 10#5 = s.reg 10#5 := by
      have within := fit i List.mem_cons_self
      have check (j : Fin 8) : ([initialHashOps j.val].all fun op => !(op.target == some 10#5)) = true := by
        revert j
        decide +kernel
      exact execute_keeps_register [initialHashOps i] s 10#5 (check ⟨i, within⟩)
    simp only [List.map_cons, dataEvents, pair, ih _ (fun j h => fit j (List.mem_cons_of_mem _ h)),
      kept, List.singleton_append]

private theorem roundEntry_data (s : CPU) :
    dataEvents roundEntryCode s = (List.range 8).map fun i => .read (s.reg 10#5 + wordOffset i) .double := by
  have rest (u : CPU) : dataEvents startCursors u = [] := rfl
  rw [roundEntryCode, dataEvents_append, rest, List.append_nil]
  change dataEvents ((List.range 8).map initialHashOps) s = _
  exact hashLoads_data s _ (by simp)

structure SHARoundsEntryMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText image base 1540 s
  pc : s.pc = base + 210#64
  even : s.pc.toNat % 2 = 0
  liveHash : RAMWindow (s.reg 10#5) 64
  hashAligned : (s.reg 10#5).toNat % 8 = 0
  hashRead : ∀ i < 8, s.mem.canRead (s.reg 10#5 + wordOffset i) 8 = true

set_option maxRecDepth 8192 in
theorem seedSHARoundsEntry_fromMemory {base : Addr} {s : CPU} (entry : SHARoundsEntryMemory base s) :
    SegmentAccess roundEntryImage roundEntryCode s (execute roundEntryCode s) := by
  have split : image.take 60 ++ roundEntryImage ++ image.drop 72 = image := by decide +kernel
  have grants (a : Access) (present : a ∈ dataEvents roundEntryCode s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [roundEntry_data, List.mem_map] at present
    obtain ⟨j, member, rfl⟩ := present
    have fit := List.mem_range.mp member
    have even : (wordOffset j).toNat % 8 = 0 := by
      rw [wordOffset, BitVec.toNat_ofNat]
      omega
    simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨aligned_add _ _ entry.hashAligned even, entry.hashRead j fit⟩,
      entry.liveHash.offset (k := 8 * j) (size := 8) (by omega) (by decide)⟩
  exact segmentFromLoadedText base (image.take 60) roundEntryImage (image.drop 72) roundEntryCode
    entry.pc entry.even (by rw [split]; exact entry.text.loaded) 1540 entry.text.ram entry.text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (grants a h).1) (fun a h => (grants a h).2)

end Crypto.Ed25519.PublicKey.RISCV64
