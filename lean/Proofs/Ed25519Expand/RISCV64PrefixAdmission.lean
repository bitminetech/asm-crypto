import Proofs.Ed25519Expand.RISCV64PrefixFootprint

namespace Crypto.Ed25519.Expand.RISCV64

open Crypto.Ed25519.PublicKey.RISCV64 (CallerText forwardEven segmentFromLoadedText replay_keepsUnwritable)

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.Keccak256 (byteLength)

private abbrev expandText := expandImage

private theorem cut (before count : Nat) :
    expandText = expandText.take before ++ (expandText.drop before).take count ++ expandText.drop (before + count) := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

private theorem prefixSegment
    {s : CPU} {base : Addr} (text : CallerText expandText base 138 s)
    (before count : Nat) (code : List Op)
    (pc : s.pc = base + BitVec.ofNat 64 (byteLength (expandText.take before)))
    (aligned : s.pc.toNat % 2 = 0)
    (margin : byteLength (expandText.take before) + byteLength ((expandText.drop before).take count) + 2 ≤ 138)
    (packed : ∀ c ∈ (expandText.drop before).take count, ChunkPacked c)
    (grants : ∀ a ∈ dataEvents code s, a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2) :
    SegmentAccess ((expandText.drop before).take count) code s (execute code s) :=
  segmentFromLoadedText base (expandText.take before) ((expandText.drop before).take count)
    (expandText.drop (before + count)) code pc aligned (cut before count ▸ text.loaded)
    138 text.ram text.exec margin packed (fun a h => (grants a h).1) (fun a h => (grants a h).2)

private theorem afterSegment {s : CPU} {base : Addr} {img : List (Array UInt8)} {code : List Op}
    (text : CallerText expandText base 138 s)
    (placed : SegmentAccess img code s (execute code s)) (checked : checkFragment img 0 code = true) :
    CallerText expandText base 138 (execute code s) := by
  obtain ⟨_, steps⟩ := fragment_replay checked (by simp) placed.imageBytes placed.executable placed.grants
  exact text.replay steps

private theorem savePacked : ∀ c ∈ expandSaveImage, ChunkPacked c := by
  unfold ChunkPacked
  decide +kernel
private theorem headerPacked : ∀ c ∈ expandHeaderImage, ChunkPacked c := by
  unfold ChunkPacked
  decide +kernel
private theorem copyPacked : ∀ c ∈ expandCopyImage, ChunkPacked c := by
  unfold ChunkPacked
  decide +kernel
private theorem callPacked : ∀ c ∈ expandCallImage, ChunkPacked c := by
  unfold ChunkPacked
  decide +kernel

private theorem copiedPc (s : CPU) : (execute expandCopy s).pc = s.pc + 24#64 := by
  change s.pc + 4#64 + 2#64 + 4#64 + 2#64 + 4#64 + 2#64 + 4#64 + 2#64 = _
  simp only [BitVec.add_assoc]
  rfl

structure ExpandPrefixAdmission (s : CPU) : Prop where
  aligned : s.pc.toNat % 2 = 0
  text : CallerText expandText s.pc 138 s
  grants : ExpandPrefixGrants s

attribute [local irreducible] execute in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
def expandSetup_fromCaller (s : CPU) (entry : ExpandPrefixAdmission s) :
    ExpandSetupPlacement s := by
  have save : SegmentAccess expandSaveImage (callerEnter 64) s (expandSave s) :=
    prefixSegment entry.text 0 14 (callerEnter 64) (by simp [byteLength]) entry.aligned (by decide +kernel)
      savePacked (prefixSave_granted s entry.grants)
  have saved : CallerText expandText s.pc 138 (expandSave s) :=
    afterSegment entry.text save (by decide +kernel)
  have savedPc : (expandSave s).pc = s.pc + 28#64 := (caller_enter_execution s 64).2.1
  have savedEven : (expandSave s).pc.toNat % 2 = 0 := by
    rw [savedPc]
    exact forwardEven _ _ entry.aligned (by decide)
  have header : SegmentAccess expandHeaderImage expandHeader (expandSave s) (expandHeaderRun (expandSave s)) :=
    prefixSegment saved 14 7 expandHeader savedPc savedEven (by decide +kernel) headerPacked
      (prefixHeader_granted s entry.grants)
  have headed : CallerText expandText s.pc 138 (expandHeaderRun (expandSave s)) :=
    afterSegment saved header (by decide +kernel)
  have headPc : (expandHeaderRun (expandSave s)).pc = s.pc + 46#64 := by
    rw [(expandHeader_effect (expandSave s)).pc, savedPc, BitVec.add_assoc]
    rfl
  have headEven : (expandHeaderRun (expandSave s)).pc.toNat % 2 = 0 := by
    rw [headPc]
    exact forwardEven _ _ entry.aligned (by decide)
  have copy : SegmentAccess expandCopyImage expandCopy (expandHeaderRun (expandSave s)) (expandCopied (expandSave s)) :=
    prefixSegment headed 21 8 expandCopy headPc headEven (by decide +kernel) copyPacked (prefixCopy_granted s entry.grants)
  have copied : CallerText expandText s.pc 138 (expandCopied (expandSave s)) :=
    afterSegment headed copy (by decide +kernel)
  have copyPc : (expandCopied (expandSave s)).pc = s.pc + 70#64 := by
    change (execute expandCopy (expandHeaderRun (expandSave s))).pc = _
    rw [copiedPc, headPc, BitVec.add_assoc]
    rfl
  have copyEven : (expandCopied (expandSave s)).pc.toNat % 2 = 0 := by
    rw [copyPc]
    exact forwardEven _ _ entry.aligned (by decide)
  have noData (u : CPU) : dataEvents expandCall u = [] := rfl
  have call : SegmentAccess expandCallImage expandCall (expandCopied (expandSave s)) (expandHashEntry (expandSave s)) :=
    prefixSegment copied 29 3 expandCall copyPc copyEven (by decide +kernel) callPacked
      (fun a h => by rw [noData] at h; contradiction)
  exact ⟨save, header, copy, call⟩

def expandPrefixCode := callerEnter 64 ++ expandHeader ++ expandCopy ++ expandCall

theorem expandPrefix_result (s : CPU) : execute expandPrefixCode s = expandHashEntry (expandSave s) := by
  rw [expandPrefixCode, execute_append, execute_append, execute_append]
  rfl

set_option maxRecDepth 8192 in
theorem expandPrefix_keepsText (s : CPU) (entry : ExpandPrefixAdmission s)
    {image : List (Array UInt8)} {base : Addr} {bytes : Nat} (text : CallerText image base bytes s) :
    CallerText image base bytes (expandHashEntry (expandSave s)) := by
  have place := expandSetup_fromCaller s entry
  have move {u : CPU} {fragment : List (Array UInt8)} {ops : List Op}
      (start : CallerText image base bytes u) (atSite : SegmentAccess fragment ops u (execute ops u))
      (decoded : checkFragment fragment 0 ops = true) : CallerText image base bytes (execute ops u) := by
    obtain ⟨_, path⟩ := fragment_replay decoded (by simp) atSite.imageBytes atSite.executable atSite.grants
    exact start.replay path
  have saved : CallerText image base bytes (expandSave s) := move text place.save (by decide +kernel)
  have headed : CallerText image base bytes (expandHeaderRun (expandSave s)) :=
    move saved place.header (by decide +kernel)
  have copied : CallerText image base bytes (expandCopied (expandSave s)) :=
    move headed place.copy (by decide +kernel)
  exact move copied place.call (by decide +kernel)

set_option maxRecDepth 8192 in
theorem expandPrefix_keepsUnwritable (s : CPU) (entry : ExpandPrefixAdmission s)
    (p : Addr) (held : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    (expandHashEntry (expandSave s)).mem.cells p = s.mem.cells p := by
  have place := expandSetup_fromCaller s entry
  have move {before : CPU} {image : List (Array UInt8)} {ops : List Op}
      (access : SegmentAccess image ops before (execute ops before)) (checked : checkFragment image 0 ops = true)
      (keep : ((before.mem.perm p).w && !(before.mem.perm p).x) = false) :
      (execute ops before).mem.cells p = before.mem.cells p := by
    obtain ⟨_, path⟩ := fragment_replay checked (by simp) access.imageBytes access.executable access.grants
    exact replay_keepsUnwritable path p keep
  have before : (expandSave s).mem.perm p = s.mem.perm p := execute_perm (callerEnter 64) s p
  have header : (expandHeaderRun (expandSave s)).mem.perm p = s.mem.perm p :=
    (execute_perm expandHeader (expandSave s) p).trans before
  have copied : (expandCopied (expandSave s)).mem.perm p = s.mem.perm p :=
    (execute_perm expandCopy (expandHeaderRun (expandSave s)) p).trans header
  have save := move place.save (by decide +kernel) held
  have head := move place.header (by decide +kernel) (by rw [before]; exact held)
  have copy := move place.copy (by decide +kernel) (by rw [header]; exact held)
  have call := move place.call (by decide +kernel) (by rw [copied]; exact held)
  exact call.trans (copy.trans (head.trans save))

end Crypto.Ed25519.Expand.RISCV64
