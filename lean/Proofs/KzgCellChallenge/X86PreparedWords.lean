import Proofs.KzgCellChallenge.X86DomainState
import Proofs.KzgCellChallenge.RISCVPreparedWords

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read byteView_write64)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell)
open RISCV64 (ordered_metadata read_word_frame)

theorem work_member {image : Image} {base : Val} (c : Invocation image base) :
    c.args.work (c.cpu.regs.get .rdx) ∈ exclusive c.args (c.cpu.regs.get .rdi)
      (c.cpu.regs.get .rdx) (frame c.cpu) := by simp [exclusive]

theorem work_valid {image : Image} {base : Val} (c : Invocation image base) :
    (c.args.work (c.cpu.regs.get .rdx)).Valid :=
  c.geometry.valid _ (List.mem_append_right _ (work_member c))

theorem work_header_room {image : Image} {base : Val} (c : Invocation image base) :
    72 ≤ (c.args.work (c.cpu.regs.get .rdx)).bytes := by
  change _ ≤ workExtent _ _
  unfold workExtent inputExtent
  omega

theorem header_frame {image : Image} {base : Val} (c : Invocation image base) (p : Val)
    (away : ¬(regionSlice (c.args.work (c.cpu.regs.get .rdx)) 24 48).Contains p) :
    (byteView (fullHeader c.cpu).mem).cells p = (byteView (headerStart c.cpu).mem).cells p := by
  rw [full_header_memory c]
  exact writeWords_outside _ _ _ 6 _ (caller_outside_delta _
    (regionSlice_valid _ _ _ (work_valid c) (work_header_room c)) _ away)

theorem header_view {image : Image} {base : Val} (c : Invocation image base) :
    View c (fullHeader c.cpu).mem := by
  refine ⟨fun p read => ?_⟩
  obtain ⟨r, listed, inside⟩ := read
  have away : ¬(regionSlice (c.args.work (c.cpu.regs.get .rdx)) 24 48).Contains p :=
    fun hit => c.geometry.readWrite _ (work_member c) _ listed _
      ⟨regionSlice_inside _ _ _ (work_valid c) (work_header_room c) _ hit, inside⟩
  have stable := read8_of_cell _ (header_frame c p away)
  rw [byteView_read, byteView_read] at stable
  exact stable.trans ((metadata_state c).view.cells p ⟨r, listed, inside⟩)

theorem fixed_words {image : Image} {base : Val} (c : Invocation image base) :
    let s := byteView (fullHeader c.cpu).mem
    let work := c.cpu.regs.get .rdx
    s.read64 work = BitVec.ofNat 64 (inputExtent c.args.commitments.size c.args.entries.size) ∧
    s.read64 (work + 8#64) = 24#64 ∧
    s.read64 (work + 16#64) = BitVec.ofNat 64 (48 + 48 * c.args.commitments.size + 2112 * c.args.entries.size) ∧
    ByteSpan s (work + 24#64) (header c.args.commitments.size c.args.entries.size) := by
  let work := c.args.work (c.cpu.regs.get .rdx)
  let m := BitVec.ofNat 64 c.args.commitments.size
  let n := BitVec.ofNat 64 c.args.entries.size
  have valid := work_valid c
  have extent : 72 ≤ work.bytes := work_header_room c
  have prior := ordered_metadata work valid (by omega) (byteView (sized c.cpu).mem)
    (BitVec.ofNat 64 (inputExtent c.args.commitments.size c.args.entries.size))
    (BitVec.ofNat 64 (48 + 48 * c.args.commitments.size + 2112 * c.args.entries.size))
  have words : let u := byteView (headerStart c.cpu).mem
      u.read64 work.base = BitVec.ofNat 64 (inputExtent c.args.commitments.size c.args.entries.size) ∧
      u.read64 (work.base + 8#64) = 24#64 ∧
      u.read64 (work.base + 16#64) = BitVec.ofNat 64 (48 + 48 * c.args.commitments.size + 2112 * c.args.entries.size) := by
    dsimp only
    rw [metadata_memory c, byteView_write64, byteView_write64, byteView_write64]
    exact prior
  have remains (off : Nat) (small : off + 8 ≤ 24) :
      (byteView (fullHeader c.cpu).mem).read64 (work.base + BitVec.ofNat 64 off) =
      (byteView (headerStart c.cpu).mem).read64 (work.base + BitVec.ofNat 64 off) :=
    read_word_frame (work := work) valid (small.trans (by omega)) extent
      (regionSlices_disjoint _ _ _ _ _ valid small extent) (fun p h => header_frame c p h)
  have size := remains 0 (by decide)
  simp only [BitVec.add_zero] at size
  have bound := c.args.extent_lt c.geometry.shaLength
  change 72 + 48 * c.args.commitments.size + 2112 * c.args.entries.size < 2 ^ 64 at bound
  have mExact : m.toNat = c.args.commitments.size := by
    change (BitVec.ofNat 64 c.args.commitments.size).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c.args.commitments.size < 2 ^ 64)]
  have nExact : n.toNat = c.args.entries.size := by
    change (BitVec.ofNat 64 c.args.entries.size).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c.args.entries.size < 2 ^ 64)]
  refine ⟨size.trans words.1, (remains 8 (by decide)).trans words.2.1, (remains 16 (by decide)).trans words.2.2, ?_⟩
  rw [full_header_memory c]
  have encoded := ARM64.prefix_written (byteView (headerStart c.cpu).mem) (work.base + 24#64) m n
  rw [mExact, nExact] at encoded
  exact encoded

end Crypto.Kzg.CellChallenge.X86_64
