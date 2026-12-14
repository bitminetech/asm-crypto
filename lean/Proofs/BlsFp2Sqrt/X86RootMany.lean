import Proofs.BlsFp2Sqrt.X86RootPath
import Proofs.BlsFp2Sqrt.ARMOutputValue
import Proofs.X86_64.Memory64

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64 byteView_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Inverse.X86_64 (region_access)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Keccak256 (byteLength)
open ARM64 (OutputRights written written_source sourceArea destinationArea sourceWordAddress outputWordAddress)

-- This projection supplies permissions only to the shared byte-memory algebra.
-- Every native access still uses the actual x86 invocation authority.
def withRootPermissions (m : Arm64.Memory) : Arm64.Memory :=
  Arm64.Memory.ofFn m.read8 (fun _ => some Arm64.Perm.rw)

theorem root_view_read (m : Arm64.Memory) (p : Val) :
    (withRootPermissions m).read64 p = m.read64 p := rfl

private theorem root_view_write8 (m : Arm64.Memory) (p : Val) (v : BitVec 8) :
    withRootPermissions (m.write8 p v) = (withRootPermissions m).write8 p v := by
  ext a
  by_cases h : a = p
  · subst a
    simp [withRootPermissions, Arm64.Memory.ofFn, Arm64.Memory.write8, Arm64.Memory.read8, Arm64.Memory.rawPerm]
    rfl
  · simp [withRootPermissions, Arm64.Memory.ofFn, Arm64.Memory.write8, Arm64.Memory.read8, h]

theorem root_view_write (m : Arm64.Memory) (p v : Val) :
    withRootPermissions (m.write64 p v) = (withRootPermissions m).write64 p v := by
  simp only [Arm64.Memory.write64, root_view_write8]

def outputView (s : Cpu) : Arm64.State :=
  let flags : Arm64.PState := { Arm64.PState.zero with z := s.flags.zf }
  let state : Arm64.State := { (default : Arm64.State) with
    mem := withRootPermissions (byteView s.mem)
    pstate := flags }
  (state.writeReg64 .x13 (s.regs.get .rsp+96#64)).writeReg64 .x14 (s.regs.get .rbx)

private theorem execute_append (a b : List Instr) (s : Cpu) :
    execute (a++b) s = execute b (execute a s) := by simp [execute, List.foldl_append]

@[simp] theorem output_view_mem (s : Cpu) :
    (outputView s).mem = withRootPermissions (byteView s.mem) := rfl
@[simp] theorem output_view_swap (s : Cpu) : (outputView s).pstate.z = s.flags.zf := rfl
@[simp] theorem output_view_src (s : Cpu) : (sourceArea (outputView s)).base = s.regs.get .rsp+96#64 := by
  simp [outputView, sourceArea, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write]
@[simp] theorem output_view_dst (s : Cpu) : (destinationArea (outputView s)).base = s.regs.get .rbx := by
  simp [outputView, destinationArea, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write]

theorem output_rights {s : Cpu} (src : (⟨s.regs.get .rsp+96#64,96⟩ : Region).Valid)
    (dst : (⟨s.regs.get .rbx,96⟩ : Region).Valid)
    (apart : (⟨s.regs.get .rbx,96⟩ : Region).Disjoint ⟨s.regs.get .rsp+96#64,96⟩) :
    OutputRights (outputView s) := by
  have srcArea : sourceArea (outputView s) = ⟨s.regs.get .rsp+96#64,96⟩ := by
    have h := output_view_src s
    change (outputView s).readReg64 .x13 = _ at h
    rw [sourceArea, h]
  have dstArea : destinationArea (outputView s) = ⟨s.regs.get .rbx,96⟩ := by
    have h := output_view_dst s
    change (outputView s).readReg64 .x14 = _ at h
    rw [destinationArea, h]
  refine ⟨srcArea.symm ▸ src, dstArea.symm ▸ dst, srcArea.symm ▸ dstArea.symm ▸ apart, ?_, ?_⟩
  · intro b i
    rfl
  · intro b i
    rfl

def rootPrefix (n : Nat) : List Instr := (List.range n).flatMap rootWord

def rootLength (n : Nat) : Nat := ((rootPrefix n).map Instr.len).sum

def rootTrace (pc sp dst : Val) : Nat → List Event
  | 0 => []
  | n+1 => rootTrace pc sp dst n ++ rootEvents (pc+BitVec.ofNat 64 (rootLength n)) sp dst n

theorem root_prefix_succ (n : Nat) : rootPrefix (n+1) = rootPrefix n ++ rootWord n := by
  rw [rootPrefix, List.range_succ, List.flatMap_append]
  simp [rootPrefix]

theorem root_length_succ (n : Nat) : rootLength (n+1) = rootLength n + ((rootWord n).map Instr.len).sum := by
  simp [rootLength, root_prefix_succ]

structure RootMany (s t : Cpu) (n : Nat) : Prop where
  memory : withRootPermissions (byteView t.mem) = written (outputView s) n
  pc : t.rip = s.rip+BitVec.ofNat 64 (rootLength n)
  flags : t.flags = s.flags
  live : t.ms = none
  other : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rsi → t.regs.get r = s.regs.get r

set_option maxRecDepth 16000 in
theorem root_many {s : Cpu} (live : s.ms = none) (rights : OutputRights (outputView s))
    (n : Nat) (short : n ≤ 6) : RootMany s (execute (rootPrefix n) s) n := by
  induction n with
  | zero => exact ⟨rfl, (BitVec.add_zero _).symm, rfl, live, fun _ _ _ _ => rfl⟩
  | succ n ih =>
    let t := execute (rootPrefix n) s
    have prev : RootMany s t n := ih (by omega)
    rw [root_prefix_succ, execute_append]
    have step := write_root t n prev.live
    refine ⟨?_, ?_, step.flags.trans prev.flags, step.active, fun r a d i => (step.other r a d i).trans (prev.other r a d i)⟩
    · have src (b : Bool) : sourceWordAddress (outputView s) b n =
          s.regs.get .rsp + (if s.flags.zf == b then BitVec.ofNat 64 (96+8*n) else BitVec.ofNat 64 (144+8*n)) := by
        unfold sourceWordAddress
        rw [output_view_src, output_view_swap]
        split <;> simp [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm]
        rw [← BitVec.add_assoc]
        rfl
      have dst (b : Bool) : outputWordAddress (outputView s) b n =
          s.regs.get .rbx + (if b then BitVec.ofNat 64 (48+8*n) else BitVec.ofNat 64 (8*n)) := by
        unfold outputWordAddress
        rw [output_view_dst]
        cases b <;> simp [BitVec.ofNat_add, BitVec.add_comm]
      have low := written_source rights n (by omega) false ⟨n, by omega⟩
      have high := written_source rights n (by omega) true ⟨n, by omega⟩
      rw [src false] at low
      rw [src true] at high
      rw [step.mem, byteView_write64, byteView_write64, root_view_write, root_view_write,
        prev.other .rbx (by decide) (by decide) (by decide), prev.flags]
      simp only [lowValue, highValue, prev.other .rsp (by decide) (by decide) (by decide), byteView_read64,
        ← root_view_read (byteView t.mem), prev.memory]
      rw [written, dst, dst, src false, src true]
      cases h : s.flags.zf <;> simp only [h, Bool.false_beq, Bool.true_beq, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, if_true, if_false] at low high ⊢ <;> rw [low, high]
    · rw [step.pc, prev.pc, root_length_succ, BitVec.ofNat_add, BitVec.add_assoc]

theorem root_packet {base : Val} {c : Invocation base} {s : Cpu}
    (pc : s.rip = base+491#64) (live : s.ms = none) (rights : OutputRights (outputView s))
    (grants : ∀ i, i < 6 → RootGrants c.authority s i)
    (n : Nat) (short : n ≤ 6) :
    AllowedPacket base c.authority 491 (rootPrefix n) s
      (rootTrace s.rip (s.regs.get .rsp) (s.regs.get .rbx) n) (execute (rootPrefix n) s) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    let t := execute (rootPrefix n) s
    have computed : RootMany s t n := root_many live rights n (by omega)
    have before := ih (by omega)
    have sp := computed.other .rsp (by decide) (by decide) (by decide)
    have dst := computed.other .rbx (by decide) (by decide) (by decide)
    have next : RootGrants c.authority t n := by
      have g := grants n (by omega)
      exact ⟨by simpa only [sp] using g.read0, by simpa only [sp] using g.read1,
        by simpa only [dst] using g.write0, by simpa only [dst] using g.write1⟩
    have address : t.rip = base+BitVec.ofNat 64 (491+rootLength n) := by
      rw [computed.pc, pc, BitVec.ofNat_add, BitVec.add_assoc]
    have fits : 491+rootLength n+((rootWord n).map Instr.len).sum ≤ byteLength instructionBytes := by
      have lt : n < 6 := by omega
      interval_cases n <;> first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel
    have rear := root_allowed c n (491+rootLength n) address computed.live next fits
    rw [computed.pc, sp, dst] at rear
    rw [root_prefix_succ, execute_append, rootTrace]
    exact append_allowed before rear

theorem root_rights_at {base : Val} {c : Invocation base} {s : Cpu} (ptr : Pointers c s)
    (acceptedCall : accepted c.cpu = true) :
    OutputRights (outputView s) ∧ ∀ i, i < 6 → RootGrants c.authority s i := by
  let src := regionSlice (frame c.cpu) 1112 96
  have srcValid : src.Valid := regionSlice_valid _ _ _ (frame_valid c) (by change 1112+96 ≤ 1264; decide)
  have srcInside (p : Val) (h : src.Contains p) : (frame c.cpu).Contains p :=
    regionSlice_inside _ _ _ (frame_valid c) (by change 1112+96 ≤ 1264; decide) p h
  have source : s.regs.get .rsp+96#64 = src.base := by
    rw [ptr.work]
    unfold workArea src regionSlice
    rw [BitVec.add_assoc]
    rfl
  have output := ptr.output
  have srcShape : src = ⟨s.regs.get .rsp+96#64,96⟩ := by rw [source]; rfl
  have dstShape : outputArea c.cpu = ⟨s.regs.get .rbx,96⟩ := by rw [output]; rfl
  have apart : (outputArea c.cpu).Disjoint src := fun p h => c.stackOutput p ⟨srcInside p h.2,h.1⟩
  refine ⟨output_rights (srcShape ▸ srcValid) (dstShape ▸ c.outputValid) (srcShape ▸ dstShape ▸ apart), ?_⟩
  intro i short
  have addrLo : s.regs.get .rsp+BitVec.ofNat 64 (96+8 * i) = src.base+BitVec.ofNat 64 (8 * i) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, source]
  have addrHi : s.regs.get .rsp+BitVec.ofNat 64 (144+8 * i) = src.base+BitVec.ofNat 64 (48+8 * i) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add, show 144#64 = 96#64+48#64 by rfl,
      ← BitVec.add_assoc _ _ (BitVec.ofNat 64 (8 * i)),
      ← BitVec.add_assoc (s.regs.get .rsp) 96#64 48#64, source]
    rw [BitVec.add_assoc]
  constructor
  · rw [addrLo]
    exact region_access src srcValid false (fun p h => c.stackRead p (srcInside p h)) (8 * i) 8 (by change 8 * i+8 ≤ 96; omega)
  · rw [addrHi]
    exact region_access src srcValid false (fun p h => c.stackRead p (srcInside p h)) (48+8 * i) 8 (by change 48+8 * i+8 ≤ 96; omega)
  · rw [output]
    exact region_access _ c.outputValid true (c.outputWrite acceptedCall) _ _ (by change 8 * i+8 ≤ 96; omega)
  · rw [output]
    exact region_access _ c.outputValid true (c.outputWrite acceptedCall) _ _ (by change 48+8 * i+8 ≤ 96; omega)

end Crypto.BlsFp2Sqrt.X86_64
