import Proofs.KzgComputeCellsAndKzgProofs.X86Resume
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.HMACSHA256 (stackRegion_valid stackRegion_slice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open X86
open Crypto.Kzg.FrInverse.X86_64 (framed framed_stack framed_pc)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside saveSlots saveRegister)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read abiPlatform)
open Crypto.X86_64 (byteView_read64)
private theorem framed_reg (s : Cpu) (r : GPR) (outside : GPR.rsp ≠ r) :
    (framed s).regs.get r = s.regs.get r := by
  simp only [framed, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister,
    Regs.get_set_ne _ _ _ _ outside]


namespace Invocation
variable {profile : Profile} {base : Val} {s : Cpu} {n : Nat} (c : Invocation rom profile base s n)
include c

theorem local_valid : (localFrame s).Valid :=
  stackRegion_valid _ _ (Nat.le_trans (by decide : 64 ≤ 2416) c.enough)

theorem local_inside : ∀ p, (localFrame s).Contains p → (frame s).Contains p := by
  have q := stack_child (used := 0) (depth := 64) c.enough (by decide)
  simpa [localFrame,frame] using q

theorem header_valid : (buffers s n).header.Valid := by
  rw [Buffers.header_eq]
  exact regionSlice_valid _ _ _ c.mapping.scratch c.mapping.header

theorem outside {p : Val} (away : ¬(frame s).Contains p) : (framed s).mem.read p = s.mem.read p := by
  have fit : 2368 + 48 ≤ (frame s).bytes := by change 2416 ≤ 2416;decide
  have d := caller_outside_delta _ (regionSlice_valid _ _ _ c.mapping.stackValid fit) p
    (fun hit => away (regionSlice_inside _ _ _ c.mapping.stackValid fit _ hit))
  have addr : (regionSlice (frame s) 2368 48).base = savedBase s := by
    unfold frame
    rw [stackRegion_slice _ _ _ _ (by decide)]
    rfl
  rw [addr] at d
  exact frame_saved_outside .entry s p d

theorem size : ((framed s).mem.readSize .q (s.regs.get .rdx)).toNat = n := by
  rw [← c.header]
  apply congrArg BitVec.toNat
  rw [byteView_read64,byteView_read64]
  apply read64_eq_of_cells
  intro i
  apply same_cell_of_read
  exact c.outside (fun hit => c.mapping.stackStorage _ ⟨hit,
    c.mapping.header_inside _ (caller_region_contains_offset _ c.header_valid _ i.isLt)⟩)

theorem target (i : Nat) (fit : i < byteLength profile.bytes) :
    canonical (base + BitVec.ofNat 64 i) = true := (c.image.rights.code i fit).1

theorem start :
    let u := execute (enterCode ++ [capacityBranch]) s
    u.rip = base + (if n < required then 138#64 else 52#64) ∧
    u.regs.get .rsp = s.regs.get .rsp - 56#64 ∧ u.ms = none ∧ u.mem = (framed s).mem ∧
    u.regs.get .rbx = s.regs.get .rdi ∧ u.regs.get .rbp = s.regs.get .rsi ∧
    u.regs.get .r12 = s.regs.get .rdx ∧
    u.regs.get .r13 = s.regs.get .rcx ∧ u.regs.get .r14 = s.regs.get .r8 := by
  have short : canonical (s.rip + 138#64) = true := by
    rw [c.pc]
    exact c.target 138 (by cases profile <;> decide +kernel)
  obtain ⟨regs,_,mem,ok⟩ := saved_facts s c.live
  have amount : (capacity (saved s)).toNat = n := by
    simp (config := {decide := true}) [capacity,regs,mem,Regs.get_set_ne,framed_reg,c.size]
  rw [enter_effect _ c.live short]
  simp (config := {decide := true}) [tested,amount,required,c.pc,regs,ok,mem,Regs.get_set_ne,framed_stack,framed_reg]
  all_goals rfl

end Invocation

end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
