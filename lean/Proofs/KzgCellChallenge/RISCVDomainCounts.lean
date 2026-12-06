import Proofs.KzgCellChallenge.RISCVDomain

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Poly1305.RISCV64 (execute)

def countSite (entries : Bool) : EndianSite := if entries then .cells else .commitments
def countOffset (entries : Bool) : Nat := if entries then 64 else 56

def countValue (args : Inputs) (entries : Bool) : Addr :=
  BitVec.ofNat 64 (if entries then args.entries.size else args.commitments.size)

theorem count_register {image : Image} {base : Addr} {c : Invocation image base} {s : CPU}
    (state : CountState c s) (entries : Bool) :
    s.reg (countSite entries).source = countValue c.args entries := by
  cases entries
  · exact state.commitments
  · exact state.entries

theorem count_store {image : Image} {base : Addr} {c : Invocation image base} {s : CPU}
    (state : CountState c s) (entries : Bool) :
    (execute (endianCode (countSite entries)) s).mem =
      s.mem.write64 (c.cpu.reg 12#5 + BitVec.ofNat 64 (countOffset entries))
        (Arm64.rev64 (countValue c.args entries)) := by
  have dest : s.reg (countSite entries).dest = c.cpu.reg 12#5 := by cases entries <;> exact state.work
  have field : (countSite entries).disp = countOffset entries := by cases entries <;> rfl
  rw [endian_effect]
  simp only [endianState, Crypto.RISCV64.memory_write, dest, field, count_register state entries, stored_reverse]

theorem count_store_args {image : Image} {base : Addr} {c : Invocation image base} {s : CPU}
    (state : CountState c s) (entries : Bool) :
    CountState c (execute (endianCode (countSite entries)) s) := by
  let work := c.args.work (c.cpu.reg 12#5)
  have listed : work ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu) := by simp [work, exclusive]
  have room : countOffset entries + 8 ≤ work.bytes := by
    cases entries <;> change _ ≤ workExtent _ _ <;> unfold countOffset workExtent inputExtent <;> simp <;> omega
  have h := state.view.updated listed (countOffset entries) 1 room (fun _ => Arm64.rev64 (countValue c.args entries))
  have view : MemoryView c (execute (endianCode (countSite entries)) s).mem := by
    rw [count_store state entries]
    simpa [writeWords] using h.1
  have keep (r : Reg) (f : (endianCode (countSite entries)).all (fun i => !(i.target == some r)) = true) :
      (execute (endianCode (countSite entries)) s).reg r = s.reg r :=
    execute_keeps_register _ s r f
  refine ⟨view, (keep _ (by cases entries <;> decide +kernel)).trans state.request,
    (keep _ (by cases entries <;> decide +kernel)).trans state.result,
    (keep _ (by cases entries <;> decide +kernel)).trans state.work,
    (keep _ (by cases entries <;> decide +kernel)).trans state.commitments,
    (keep _ (by cases entries <;> decide +kernel)).trans state.entries,
    (keep _ (by cases entries <;> decide +kernel)).trans state.stack⟩

theorem count_rights {image : Image} {base : Addr} {c : Invocation image base} {s : CPU}
    (state : CountState c s) (entries : Bool) :
    ∀ j < 8, s.mem.canWrite (endianAddress (countSite entries) s j) 1 = true := by
  intro j inside
  let work := c.args.work (c.cpu.reg 12#5)
  have listed : work ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu) := by simp [work, exclusive]
  have room : countOffset entries + j + 1 ≤ work.bytes := by
    cases entries <;> change _ ≤ workExtent _ _ <;> unfold countOffset workExtent inputExtent <;> simp <;> omega
  have dest : s.reg (countSite entries).dest = c.cpu.reg 12#5 := by cases entries <;> exact state.work
  have field : (countSite entries).disp = countOffset entries := by cases entries <;> rfl
  rw [endianAddress, dest, field]
  exact state.view.write listed _ 1 room

theorem done_prefix_words {image : Image} {base : Addr} (c : Invocation image base) :
    (doneDomain c.cpu).mem = writeWords (headerStart c.cpu).mem (c.cpu.reg 12#5 + 24#64)
      (Crypto.Kzg.CellChallenge.ARM64.prefixWord (countValue c.args false) (countValue c.args true)) 6 := by
  have first := fixed_domain_args c
  have second : CountState c (countDomain c.cpu) := count_store_args first false
  have hi : (doneDomain c.cpu).mem = (countDomain c.cpu).mem.write64
      (c.cpu.reg 12#5 + 64#64) (Arm64.rev64 (countValue c.args true)) := count_store second true
  have lo : (countDomain c.cpu).mem = (firstDomain c.cpu).mem.write64
      (c.cpu.reg 12#5 + 56#64) (Arm64.rev64 (countValue c.args false)) := count_store first false
  rw [hi, lo, fixed_domain_words c]
  simp [writeWords, Crypto.Kzg.CellChallenge.ARM64.prefixWord, countValue, countOffset, BitVec.add_assoc]

end Crypto.Kzg.CellChallenge.RISCV64
