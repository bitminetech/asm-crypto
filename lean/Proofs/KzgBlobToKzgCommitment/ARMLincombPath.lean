import Proofs.KzgBlobToKzgCommitment.ARMEdges
import Proofs.KzgBlobToKzgCommitment.ARMArguments
import Proofs.KzgBlobToKzgCommitment.Ownership
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.ARM64

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation observedAccessEvent)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append call_state)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.X25519.Mul.ARM64 (mov movz)
open Crypto.Baseline (CallAccess)
variable {base : Word} {s u : State} {size : Nat} {c : Invocation rom base s size}

open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

theorem Idle.grant_length (h : Idle c u) (ready : (buffers s size).Ready) :
    u.mem.canWrite (buffers s size).length.base 8 = true := by
  have grant := caller_region_write u.mem _ ready.length_valid
    (fun p hit => h.write p (.inr (.inl (ready.length_inside p hit)))) 0 8 (by change 0 + 8 ≤ 8;decide)
  simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] using grant

theorem Idle.grant_arena (h : Idle c u) (ready : (buffers s size).Ready) :
    u.mem.canWrite (buffers s size).arena.base 8 = true := by
  have grant := caller_region_write u.mem _ ready.arena_valid
    (fun p hit => h.write p (.inr (.inl (ready.arena_inside p hit)))) 0 8 (by change 0 + 8 ≤ 168232;decide)
  simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] using grant

def headerEvent (pc sp addr : Word) : InstructionObservation :=
  ⟨pc,pc + 4#64,sp,sp,[⟨true,addr,8⟩]⟩


def preTrace (pc sp count work : Word) : Trace :=
  [straightObs (pc + 0#64) sp,
   straightObs (pc + 4#64) sp,
   straightObs (pc + 8#64) sp,
   straightObs (pc + 12#64) sp,
   straightObs (pc + 16#64) sp,
   straightObs (pc + 20#64) sp,
   headerEvent (pc + 24#64) sp count,
   straightObs (pc + 28#64) sp,
   straightObs (pc + 32#64) sp,
   headerEvent (pc + 36#64) sp work,
   straightObs (pc + 40#64) sp,
   straightObs (pc + 44#64) sp,
   straightObs (pc + 48#64) sp,
   straightObs (pc + 52#64) sp,
   straightObs (pc + 56#64) sp,
   straightObs (pc + 60#64) sp]

def lincombTrace (base sp count work : Word) : Trace :=
  preTrace (base + 88#64) sp count work ++ [⟨base + 152#64,lincombBase base,sp,sp,[]⟩]

theorem observe_pre (s : State)
    (length : s.mem.canWrite (s.readReg64 .x23 + 131216#64) 8 = true)
    (space : s.mem.canWrite (s.readReg64 .x23 + 131224#64) 8 = true) :
    decodedEvents prepareLincomb s = preTrace s.pc s.sp
      (s.readReg64 .x23 + 131216#64) (s.readReg64 .x23 + 131224#64) := by
  simp (config := {decide := true}) [State.readReg64, RegFile.read,Reg.x23] at length space
  simp (config := {decide := true}) [decodedEvents,preTrace,headerEvent,straightObs,instructionObservation,Crypto.ARM64.Imported.dataAccesses,prepareLincomb,allocate,headers,arguments,
    mov,movz,execInstWithSvc,execLogicalShift,execAddSubShift,
    Crypto.ARM64.Imported.addWithCarry64_add,execAddSubImm,evalAddSub,evalLogical,shiftVal,shift64,
    execMoveWide,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
    Memory.writeSized,State.setMem,State.writeReg,State.readReg,State.writeReg64,State.readReg64,
    State.advancePC,State.setPC,RegFile.read,RegFile.write,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,
    Reg.x10,Reg.x19,Reg.x23,Reg.x24,Reg.xzr,BitVec.add_assoc,length,space]
  all_goals rfl


theorem lincomb_path (h : Idle c u) (pc : u.pc = base + 88#64) (live : u.status = .Running)
    (ready : (buffers s size).Ready) (poly : u.readReg64 .x23 = (buffers s size).poly.base) :
    LinkedExecution (imageAt base) u (lincombTrace base u.sp (buffers s size).length.base (buffers s size).arena.base)
      (runDecoded (prepareLincomb ++ [lincombCall]) u) ∧
    Allowed rom base s size (lincombTrace base u.sp (buffers s size).length.base (buffers s size).arena.base) := by
  have lengthPtr : u.readReg64 .x23 + 131216#64 = (buffers s size).length.base := by
    rw [poly]
    simp only [Buffers.poly,Buffers.length,regionSlice,BitVec.add_assoc]
    rfl
  have arenaPtr : u.readReg64 .x23 + 131224#64 = (buffers s size).arena.base := by
    rw [poly]
    simp only [Buffers.poly,Buffers.arena,regionSlice,BitVec.add_assoc]
    rfl
  have length := h.grant_length ready
  have space := h.grant_arena ready
  rw [← lengthPtr] at length
  rw [← arenaPtr] at space
  constructor
  · have effect := prepare_lincomb_effect u length space
    have head := straight lincomb_checked pc h.toIntact.loaded (by rw [effect];exact live)
    rw [effect] at head
    have site : (lincombReady u).pc = base + BitVec.ofNat 64 152 := by
      simp only [lincombReady,State.setPC]
      rw [pc,BitVec.add_assoc]
      rfl
    have edge : execute lincombCall (lincombReady u) =
        ((lincombReady u).writeReg64 .lr (base + 156#64)).setPC (lincombBase base) := by
      rw [lincombCall,call_state,site,BitVec.add_assoc,BitVec.add_assoc]
      rfl
    have tail := jump lincomb_decoded (.call _) site (by decide) (head.keeps_code h.toIntact.loaded) live
      (by rw [edge];exact live)
    have path := head.append tail
    have final : instructionObservation lincombCall (lincombReady u) =
        ⟨base + 152#64,lincombBase base,u.sp,u.sp,[]⟩ := by
      unfold instructionObservation
      rw [site]
      change InstructionObservation.mk _ (execute lincombCall (lincombReady u)).pc _ (execute lincombCall (lincombReady u)).sp _ = _
      rw [edge]
      rfl
    rw [observe_pre u length space,lengthPtr,arenaPtr,final,pc] at path
    rw [run_append,effect]
    exact path
  · intro e mem
    simp only [lincombTrace,preTrace,BitVec.add_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl
    · exact c.fetch 88 (by decide) (base + 88#64 + 4#64) u.sp
    · exact c.fetch 92 (by decide) (base + 92#64 + 4#64) u.sp
    · exact c.fetch 96 (by decide) (base + 96#64 + 4#64) u.sp
    · exact c.fetch 100 (by decide) (base + 100#64 + 4#64) u.sp
    · exact c.fetch 104 (by decide) (base + 104#64 + 4#64) u.sp
    · exact c.fetch 108 (by decide) (base + 108#64 + 4#64) u.sp
    · refine ⟨?_,?_,fun _ h => h.elim,fun _ h => h.elim⟩
      · rintro p (⟨i,hi,rfl⟩ | ⟨a,ha,read,_⟩)
        · exact (c.fetch 112 (by decide) (base + 116#64) u.sp).1 _ (.inl ⟨i,hi,rfl⟩)
        · obtain rfl := List.mem_singleton.mp ha
          contradiction
      · rintro p ⟨a,ha,_,i,hi,rfl⟩
        obtain rfl := List.mem_singleton.mp ha
        exact .inr (.inl (ready.length_inside _
          (caller_region_contains_offset _ ready.length_valid i hi)))
    · exact c.fetch 116 (by decide) (base + 116#64 + 4#64) u.sp
    · exact c.fetch 120 (by decide) (base + 120#64 + 4#64) u.sp
    · refine ⟨?_,?_,fun _ h => h.elim,fun _ h => h.elim⟩
      · rintro p (⟨i,hi,rfl⟩ | ⟨a,ha,read,_⟩)
        · exact (c.fetch 124 (by decide) (base + 128#64) u.sp).1 _ (.inl ⟨i,hi,rfl⟩)
        · obtain rfl := List.mem_singleton.mp ha
          contradiction
      · rintro p ⟨a,ha,_,i,hi,rfl⟩
        obtain rfl := List.mem_singleton.mp ha
        exact .inr (.inl (ready.arena_inside _
          (caller_region_contains_offset _ ready.arena_valid i (Nat.lt_trans (show i < 8 from hi) (by change 8 < 168232; decide)))))
    · exact c.fetch 128 (by decide) (base + 128#64 + 4#64) u.sp
    · exact c.fetch 132 (by decide) (base + 132#64 + 4#64) u.sp
    · exact c.fetch 136 (by decide) (base + 136#64 + 4#64) u.sp
    · exact c.fetch 140 (by decide) (base + 140#64 + 4#64) u.sp
    · exact c.fetch 144 (by decide) (base + 144#64 + 4#64) u.sp
    · exact c.fetch 148 (by decide) (base + 148#64 + 4#64) u.sp
    · exact c.fetch 152 (by decide) (lincombBase base) u.sp

#print axioms lincomb_path
end Crypto.Kzg.BlobToKzgCommitment.ARM64
