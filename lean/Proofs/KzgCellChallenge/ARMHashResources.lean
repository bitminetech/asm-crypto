import Proofs.KzgCellChallenge.ARMTranscript
import Proofs.KzgCellChallenge.ARMCalls

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid disjoint_subsets stackRegion
  stackRegion_aligned frame_base_end)
open Crypto.HMACSHA256.ARM64 (ShaResources)

theorem hash_regs {image : Image} {base : Word} {c : Invocation image base} {s : State}
    (ready : TranscriptBuilt c s) :
    let entry := CallSite.hash.entry image base s
    entry.readReg64 .x0 = c.cpu.readReg64 .x2 ∧
      entry.readReg64 .x1 = (c.args.digest (c.cpu.readReg64 .x2)).base ∧
      entry.readReg64 .x19 = c.cpu.readReg64 .x0 ∧
      entry.readReg64 .x24 = (c.args.digest (c.cpu.readReg64 .x2)).base ∧
      entry.sp = c.cpu.sp - 96#64 := by
  exact ⟨ready.work, ready.cursor, ready.result, ready.cursor, ready.stack⟩

theorem hash_input {image : Image} {base : Word} {c : Invocation image base} {s : State}
    (ready : TranscriptBuilt c s) :
    callerInput (CallSite.hash.entry image base s) (c.args.input 0).bytes =
      c.args.input (c.cpu.readReg64 .x2) := by
  unfold callerInput Inputs.input input regionSlice workspace
  rw [(hash_regs ready).1]
  congr 1
  simp [BitVec.add_zero]

theorem hash_output {image : Image} {base : Word} {c : Invocation image base} {s : State}
    (ready : TranscriptBuilt c s) :
    callerOutput (CallSite.hash.entry image base s) = c.args.digest (c.cpu.readReg64 .x2) := by
  unfold callerOutput
  rw [(hash_regs ready).2.1]
  rfl

theorem hash_stack {image : Image} {base : Word} {c : Invocation image base} {s : State}
    (ready : TranscriptBuilt c s) :
    callerStack (CallSite.hash.entry image base s) = regionSlice (frame c.cpu) 0 416 := by
  unfold callerStack entryStack
  rw [(hash_regs ready).2.2.2.2, regionSlice, frame, stackRegion]
  congr 1
  bv_omega

theorem hash_resources {image : Image} {base : Word} {c : Invocation image base} {s : State}
    (ready : TranscriptBuilt c s)
    (slow : image.fast = false) (loaded : (text image base .sha).CodeLoaded s.mem) :
    ShaResources (shaBase image base) (CallSite.hash.entry image base s) (c.args.input 0).bytes := by
  simp only [text, slow, Bool.false_eq_true, if_false] at loaded
  let work := c.args.work (c.cpu.readReg64 .x2)
  let sha := callerImage (shaBase image base)
  let entry := CallSite.hash.entry image base s
  let m := callerInput entry (c.args.input 0).bytes
  let d := callerOutput entry
  let stack := callerStack entry
  let f := frame c.cpu
  have wm : work ∈ exclusive c.args (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2) f := by simp [work, exclusive]
  have fm : f ∈ exclusive c.args (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2) f := by simp [exclusive]
  have shaMem : sha ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := by simp [sha, shared, codeRegions, hashRegion, slow, callerImage]
  have validWork := work_valid c
  have validFrame := c.geometry.valid _ (List.mem_append_right _ fm)
  have mess : m = c.args.input (c.cpu.readReg64 .x2) := hash_input ready
  have output : d = c.args.digest (c.cpu.readReg64 .x2) := hash_output ready
  have stackArea : stack = regionSlice f 0 416 := hash_stack ready
  have messInside (p : Word) (inside : m.Contains p) : work.Contains p := by
    rw [mess] at inside
    exact input_inside validWork p inside
  have digestInside (p : Word) (inside : d.Contains p) : work.Contains p := by
    rw [output] at inside
    exact digest_inside validWork p inside
  have stackInside (p : Word) (inside : stack.Contains p) : f.Contains p := by
    rw [stackArea] at inside
    exact regionSlice_inside _ _ _ validFrame (by change _ ≤ 512; decide) p inside
  have isRead (r : Region) (inside : ∀ p, r.Contains p → c.scope.protected p) :
      ∀ p, r.Contains p → entry.mem.canRead p 1 = true :=
    fun p hit => ready.view.readable p 1 (c.readable p (inside p hit))
  have isWrite (r : Region) (inside : ∀ p, r.Contains p → c.scope.exclusive p) :
      ∀ p, r.Contains p → entry.mem.canWrite p 1 = true := by
    intro p hit
    change s.mem.canWrite p 1 = true
    unfold Arm64.Memory.canWrite
    rw [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm ready.view.permissions (fun g => g.w && !g.x) _ _]
    exact c.writable p (inside p hit)
  have r := hash_regs ready
  have workAligned : (c.cpu.readReg64 .x2).toNat % 8 = 0 :=
    c.geometry.aligned work (List.mem_append_right _ wm)
  have digestAligned : (c.args.digest (c.cpu.readReg64 .x2)).base.toNat % 8 = 0 := by
    change (c.cpu.readReg64 .x2 + BitVec.ofNat 64 (inputExtent _ _)).toNat % 8 = 0
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold inputExtent
    omega
  refine ⟨loaded, ?_, ?_, ?_, ?_, ?_, ?_, ?_, c.geometry.valid sha (List.mem_append_left _ shaMem),
    ?_, ?_, ?_, ?_, ?_,
    isRead m (fun p hit => .inr ⟨work, wm, messInside p hit⟩),
    isRead stack (fun p hit => .inr ⟨f, fm, stackInside p hit⟩),
    isWrite stack (fun p hit => ⟨f, fm, stackInside p hit⟩),
    isWrite d (fun p hit => ⟨work, wm, digestInside p hit⟩)⟩
  · exact r.1 ▸ workAligned
  · exact r.2.1 ▸ digestAligned
  · change entry.sp.toNat % 16 = 0
    rw [show entry.sp = _ from r.2.2.2.2]
    exact stackRegion_aligned _ 96 c.stackAligned (by decide) (by have := c.stackAvailable; omega)
  · change 416 ≤ entry.sp.toNat
    rw [show entry.sp = _ from r.2.2.2.2]
    have endAddr := frame_base_end c.cpu.sp 96 (by have := c.stackAvailable; omega)
    have available := c.stackAvailable
    omega
  · change m.Valid
    rw [mess]
    exact input_valid validWork
  · change d.Valid
    rw [output]
    exact digest_valid validWork
  · change stack.Valid
    rw [stackArea]
    exact regionSlice_valid _ _ _ validFrame (by change _ ≤ 512; decide)
  · intro p hit
    change d.Contains p ∧ m.Contains p at hit
    rw [mess] at hit
    rw [output] at hit
    exact digest_separate validWork p hit.symm
  · exact disjoint_subsets c.geometry.workStack digestInside stackInside
  · exact disjoint_subsets (c.geometry.readWrite _ wm _ shaMem) digestInside (fun _ h => h)
  · exact disjoint_subsets (fun p hit => c.geometry.workStack p hit.symm) stackInside messInside
  · exact disjoint_subsets (c.geometry.readWrite _ fm _ shaMem) stackInside (fun _ h => h)

end Crypto.Kzg.CellChallenge.ARM64
