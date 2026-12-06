import Proofs.Ed25519ScalarReduce.X86LowerValue
import Proofs.KzgFrMul.X86Access

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter execute_append)
open Crypto.HMACSHA256.X86_64 (savedBase saveSlots)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.Ed25519.PublicKey.X86_64 (snapshotWords snapshotWords_keepsRegister)
open Crypto.Kzg.FrMul.X86_64 (DataGrants DataPermitted dataAccesses data_grants_append push_grants pushInstruction)

private theorem reserve_shape : callerEnter 136 7 = saveSlots.map pushInstruction ++
    [⟨.bin .sub .q (.reg .rsp) (.imm 136), 7⟩] := by decide +kernel

private theorem Invocation.saved_write {base : Val} (call : Invocation base) (off : Nat) (fits : off + 8 ≤ 48) :
    DataPermitted call.authority ⟨true, savedBase call.cpu + BitVec.ofNat 64 off, 8⟩ := by
  rintro p ⟨i, inside, rfl⟩
  change i < 8 at inside
  have location : savedBase call.cpu = (scratchRegion call.cpu).base + 192#64 := by
    change call.cpu.regs.get .rsp - 48#64 = call.cpu.regs.get .rsp - 240#64 + 192#64
    bv_omega
  rw [location, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have delta : 192#64 + BitVec.ofNat 64 (off + i) = BitVec.ofNat 64 (192 + off + i) := by
    rw [Nat.add_assoc, BitVec.ofNat_add 192 (off + i)]
  rw [delta]
  exact call.scratchWrite _ (caller_region_contains_offset _ call.scratch.extent _ (by
    change 192 + off + i < 240
    omega))

theorem Invocation.reserve_grants {base : Val} (call : Invocation base) :
    DataGrants call.authority (callerEnter 136 7) call.cpu := by
  rw [reserve_shape, data_grants_append]
  refine ⟨push_grants saveSlots (savedBase call.cpu) call.cpu call.live ?_ ?_, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩
  · change call.cpu.regs.get .rsp = call.cpu.regs.get .rsp - 48#64 + 48#64
    exact (BitVec.sub_add_cancel _ _).symm
  · exact call.saved_write

private theorem capture_grants (auth : Authority) (s : Cpu) : DataGrants auth capturePointers s :=
  ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

private theorem lower_args_grants (auth : Authority) (s : Cpu) : DataGrants auth mulLowerArgs s :=
  ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

private theorem one_copy_grants {auth : Authority} (s : Cpu) (i : Nat) (live : s.ms = none)
    (readable : DataPermitted auth ⟨false, s.regs.get .rdi + BitVec.ofNat 64 (8 * i), 8⟩)
    (writable : DataPermitted auth ⟨true, s.regs.get .rsp + BitVec.ofNat 64 (8 * i), 8⟩) :
    DataGrants auth (copyWord i) s := by
  let ea : Ea := {base := some .rdi, disp := BitVec.ofNat 64 (8 * i)}
  let read : Instr := ⟨.mov .q (.reg .rax) (.mem ea), if i = 0 then 3 else 4⟩
  let write : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 (8 * i)}) (.reg .rax),
    if i = 0 then 4 else 5⟩
  have moveRead : (step read s).regs.get .rsp = s.regs.get .rsp := by
    change (step ⟨.mov .q (.reg .rax) (.mem ea), _⟩ s).regs.get .rsp = _
    rw [step_mov_reg_mem .q _ _ live rfl]
    exact Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)
  have readAccess : dataAccesses s read = some [⟨false, s.regs.get .rdi + BitVec.ofNat 64 (8 * i), 8⟩] := by
    simp [read, ea, dataAccesses, Crypto.P256.ModAdd.X86_64.dataAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]
  have writeAccess : dataAccesses (step read s) write = some [⟨true, s.regs.get .rsp + BitVec.ofNat 64 (8 * i), 8⟩] := by
    simp [write, dataAccesses, Crypto.P256.ModAdd.X86_64.dataAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, moveRead]
  change DataGrants auth [read, write] s
  exact ⟨⟨_, readAccess, fun _ h => List.mem_singleton.mp h ▸ readable⟩,
    ⟨_, writeAccess, fun _ h => List.mem_singleton.mp h ▸ writable⟩, trivial⟩

private theorem partial_copies_granted (auth : Authority) (s : Cpu) (live : s.ms = none) (n : Nat)
    (fits : n ≤ 8)
    (reads : ∀ i < n, DataPermitted auth ⟨false, s.regs.get .rdi + BitVec.ofNat 64 (8 * i), 8⟩)
    (writes : ∀ i < n, DataPermitted auth ⟨true, s.regs.get .rsp + BitVec.ofNat 64 (8 * i), 8⟩) :
    DataGrants auth ((List.range n).flatMap copyWord) s := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, data_grants_append]
    refine ⟨ih (by omega) (fun i h => reads i (by omega)) (fun i h => writes i (by omega)), ?_⟩
    have same : (List.range n).flatMap copyWord = snapshotWords .rdi 0 n := by
      unfold snapshotWords
      apply List.flatMap_congr
      intro i hit
      have bound := List.mem_range.mp hit
      have small : 8 * i < 128 := by omega
      simp [copyWord, Crypto.Ed25519.PublicKey.X86_64.snapshotWord, small]
      exact ⟨rfl, rfl⟩
    rw [same]
    have src := snapshotWords_keepsRegister s .rdi 0 live .rdi (by decide) n
    have dst := snapshotWords_keepsRegister s .rdi 0 live .rsp (by decide) n
    apply one_copy_grants _ _ src.2
    · rw [src.1]; exact reads n (by omega)
    · rw [dst.1]; exact writes n (by omega)

theorem Invocation.copy_grants {base : Val} (call : Invocation base) :
    DataGrants call.authority snapshots (captured call.cpu) := by
  have cap := captured_fields base call.cpu call.live call.entry
  apply partial_copies_granted _ _ cap.alive 8 (by decide)
  · intro i hi
    rw [cap.input]
    rintro p ⟨j, bound, rfl⟩
    exact call.input.read _ (call.input_cell ⟨i, hi⟩ ⟨j, bound⟩)
  · intro i hi
    rw [show (captured call.cpu).regs.get .rsp = (snapshotRegion call.cpu).base from cap.stack]
    rintro p ⟨j, bound, rfl⟩
    have valid : (snapshotRegion call.cpu).Valid := by
      rw [snapshot_slice]
      exact Crypto.HMACSHA256.regionSlice_valid _ 56 64 call.scratch.extent (by change 120 ≤ 240; decide)
    change j < 8 at bound
    have here : (snapshotRegion call.cpu).Contains
        ((snapshotRegion call.cpu).base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ valid _ (by change 8 * i + j < 64; omega)
    rw [snapshot_slice] at here ⊢
    exact call.scratchWrite _ (regionSlice_inside _ 56 64 call.scratch.extent (by change 120 ≤ 240; decide) _ here)

theorem Invocation.prefix_grants {base : Val} (call : Invocation base) :
    DataGrants call.authority (setup ++ mulLowerArgs) call.cpu := by
  rw [data_grants_append, exact_setup_effect _ call.live]
  refine ⟨?_, lower_args_grants _ _⟩
  rw [setup_shape, data_grants_append]
  refine ⟨?_, ?_⟩
  · rw [data_grants_append]
    exact ⟨call.reserve_grants, capture_grants _ _⟩
  · rw [capture_prefix _ call.live]
    exact call.copy_grants

theorem Invocation.prefix_path {base : Val} (call : Invocation base) :
    ∃ events, LinkedRun base call.authority call.cpu events (beforeFirst call.cpu) ∧
      events.length = (setup ++ mulLowerArgs).length := by
  have entry : call.cpu.rip = base + BitVec.ofNat 64 0 := by
    simpa using call.entry
  have awake : (execute (setup ++ mulLowerArgs) call.cpu).ms = none := by
    rw [prefix_effect _ call.live]
    exact call.first_arguments.2.2.2.2.2.2.2.2.2
  obtain ⟨events, path, length⟩ := call.entry_fragment entry_sites.1 entry (call.code .entry) call.prefix_grants awake
  rw [prefix_effect _ call.live] at path
  exact ⟨events, path, length⟩

theorem Invocation.path_through_lower {base : Val} (call : Invocation base) :
    ∃ prefixEvents lowerEvents answer,
      LinkedRun base call.authority call.cpu (prefixEvents ++ lowerEvents) (afterLower base call.cpu) ∧
      LowerRun call lowerEvents answer := by
  obtain ⟨prefixEvents, prefixPath, _⟩ := call.prefix_path
  obtain ⟨lowerEvents, answer, lowerPath⟩ := call.lower_run
  exact ⟨prefixEvents, lowerEvents, answer, prefixPath.append lowerPath.path, lowerPath⟩

end Crypto.Ed25519.ScalarReduce.X86_64
