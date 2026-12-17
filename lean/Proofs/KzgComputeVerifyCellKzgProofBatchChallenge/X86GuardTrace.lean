import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Completed
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 30000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.X86_64 (platformState byteView_write64)

open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Kzg.FrInverse.X86_64 (return_public return_grants)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.X86_64 (savedReg)

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}
open Crypto.Poly1305.X86_64 (localAccesses)

open Crypto.HMACSHA256.X86_64 (saveSlots)
open Crypto.HMACSHA256.X86_64 (saveRegister)
open Crypto.Kzg.FrMul.X86_64 (pushInstruction call_push_step)
open Crypto.ARM64.Imported (DataAccess)

namespace GuardTrace

private theorem join (l h : List Instr) (s : Cpu) :
    parentTrace (l ++ h) s = parentTrace l s ++ parentTrace h (execute l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons i more ih =>
    simp only [List.cons_append,parentTrace,ih,execute,List.foldl_cons]

private theorem tail_same (a : Arguments s b q) (c : Arguments u b q)
    (pos : s.rip = u.rip) (level : s.regs.get .rsp = u.regs.get .rsp)
    : parentTrace (capture ++ (enter.drop 18 ++ capacity)) s = parentTrace (capture ++ (enter.drop 18 ++ capacity)) u := by
  rw [enter_bytes,capacity_bytes]
  simp (config := {decide := true}) [parentTrace,observes_eq,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,step,Cpu.stopped,
      Cpu.readOperand,Cpu.getReg,Ea.addr,Ea.offset,Value.trunc_q,Cpu.setFlags,Cpu.setRip,
      Cpu.readMem,Size.bytes,BitVec.add_assoc,Cpu.setReg,Cpu.writeOperand,
      Value.writeView_q,Regs.get_set_ne,Regs.get_set_same,Cpu.writeMem,
      Flags.shiftCount,a.live,c.live,
      capture,enterOps,capacityOps,a.commitments,a.commitmentIndices,a.dest,c.commitments,c.commitmentIndices,c.dest,pos,level]

private theorem frame_public (slots : List (GPR × Nat)) {s t : Cpu} (frame : Val)
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    publicEvents (slots.map pushInstruction ++ [⟨.bin .sub .q (.reg .rsp) (.imm frame), 4⟩]) s =
      publicEvents (slots.map pushInstruction ++ [⟨.bin .sub .q (.reg .rsp) (.imm frame), 4⟩]) t := by
  induction slots generalizing s t with
  | nil =>
    change [(s.rip, _, ([] : List DataAccess))] = [(t.rip, _, [])]
    rw [pc]
  | cons slot rest ih =>
    simp only [List.map_cons, List.cons_append, publicEvents, call_push_step _ _ ls, call_push_step _ _ lt]
    have head : (s.rip, pushInstruction slot, (localAccesses s (pushInstruction slot)).getD []) =
        (t.rip, pushInstruction slot, (localAccesses t (pushInstruction slot)).getD []) := by
      change (s.rip, pushInstruction slot, [(⟨true, s.regs.get .rsp - 8#64, 8⟩ : DataAccess)]) = _
      change _ = (t.rip, pushInstruction slot, [(⟨true, t.regs.get .rsp - 8#64, 8⟩ : DataAccess)])
      rw [pc, sp]
    have r := ih (s := saveRegister s slot) (t := saveRegister t slot) ls lt
      (by simp only [saveRegister, pc]) (by simp only [saveRegister, Regs.get_set_same, sp])
    exact congrArg₂ List.cons head r

private theorem public_eq (code : List Instr) (s : Cpu) : parentTrace code s = publicEvents code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [parentTrace,publicEvents,observes_eq,ih]

theorem trace_same (a : EntryData s b q fixed) (c : EntryData u b q fixed)
    (pos : s.rip = u.rip) (level : s.regs.get .rsp = u.regs.get .rsp) :
    Block.entry.trace s = Block.entry.trace u := by
  rw [Block.trace,Block.trace,Block.code,entry_split,join _ _ s,join _ _ u]
  refine congrArg₂ (· ++ ·) ?_ ?_

  · rw [public_eq,public_eq]
    exact frame_public saveSlots 24 a.live c.live pos level
  · rw [frame_effect _ a.live,frame_effect _ c.live]
    exact tail_same a.arguments c.arguments (by rw [framed_pc,framed_pc,pos])
      (by rw [framed_stack,framed_stack,level])

#print axioms trace_same
end GuardTrace
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
