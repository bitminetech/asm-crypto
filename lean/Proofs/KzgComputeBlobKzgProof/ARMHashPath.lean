import Proofs.KzgComputeBlobKzgProof.ARMHashArgs
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 3800

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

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

theorem Idle.grant (h : Idle c u) (ready : (buffers s size).Ready) :
    u.mem.canWrite (buffers s size).transcript.base 8 = true := by
  have grant := caller_region_write u.mem _ ready.transcript_valid
    (fun p hit => h.write p (.inr (.inl (ready.transcript_inside p hit)))) 0 8 (by change 0 + 8 ≤ 131240;decide)
  simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] using grant

def headerEvent (pc sp addr : Word) : InstructionObservation :=
  ⟨pc,pc + 4#64,sp,sp,[⟨true,addr,8⟩]⟩

def hashTrace (base sp addr : Word) : Trace :=
  [straightObs (base + 108#64) sp,straightObs (base + 112#64) sp,straightObs (base + 116#64) sp,straightObs (base + 120#64) sp,straightObs (base + 124#64) sp,straightObs (base + 128#64) sp,
   headerEvent (base + 132#64) sp addr,⟨base + 136#64,hashBase base,sp,sp,[]⟩]

theorem hash_path (h : Idle c u) (pc : u.pc = base + 108#64) (live : u.status = .Running)
    (ready : (buffers s size).Ready) (point : u.readReg64 .x25 = (buffers s size).scalar.base) :
    LinkedExecution (imageAt base) u (hashTrace base u.sp (buffers s size).transcript.base)
      (runDecoded (prepareHash ++ [hashCall]) u) ∧
    Allowed rom base s size (hashTrace base u.sp (buffers s size).transcript.base) := by
  have dest : u.readReg64 .x25 + 208#64 = (buffers s size).transcript.base := by
    rw [point]
    simp only [Buffers.scalar,Buffers.transcript,regionSlice,BitVec.add_assoc]
    rfl
  have grant := h.grant ready
  rw [← dest] at grant
  constructor
  · have effect := prepare_hash_effect u grant
    have head := straight hash_checked pc h.toIntact.loaded (by rw [effect];exact live)
    rw [effect] at head
    have site : (hashReady u).pc = base + BitVec.ofNat 64 136 := by
      change u.pc + 28#64 = _
      rw [pc,BitVec.add_assoc]
      rfl
    have edge : execute hashCall (hashReady u) =
        ((hashReady u).writeReg64 .lr (base + 140#64)).setPC (hashBase base) := by
      rw [hashCall,call_state,site,BitVec.add_assoc,BitVec.add_assoc]
      rfl
    have tail := jump hash_decoded (.call _) site (by decide) (head.keeps_code h.toIntact.loaded) live
      (by rw [edge];exact live)
    have path := head.append tail
    have trace : decodedEvents prepareHash u = [straightObs (u.pc) u.sp,
        straightObs (u.pc + 4#64) u.sp,
        straightObs (u.pc + 4#64 + 4#64) u.sp,
        straightObs (u.pc + 4#64 + 4#64 + 4#64) u.sp,
        straightObs (u.pc + 4#64 + 4#64 + 4#64 + 4#64) u.sp,
        straightObs (u.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64) u.sp,
        headerEvent (u.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64) u.sp (u.readReg64 .x25 + 208#64)] := by
      let first := prepareHash.take 6
      let st : Instr := .str .W64 .x9 (.Offset .x2 0)
      have prepare : prepareHash = first ++ [st] := rfl
      have reg : (runDecoded first u).readReg64 .x2 = u.readReg64 .x25 + 208#64 := by
        simp (config := {decide := true}) [first,prepareHash,runDecoded,mov,movz,
          execInstWithSvc,execLogicalShift,Crypto.ARM64.Imported.addWithCarry64_add,execAddSubImm,evalAddSub,
          evalLogical,shiftVal,shift64,execMoveWide,State.writeReg,State.readReg,
          State.writeReg64,State.readReg64,State.advancePC,State.setPC,RegFile.read,RegFile.write,Reg.x0,Reg.x1,
          Reg.x2,Reg.x3,Reg.x9,Reg.x20,Reg.x21,Reg.x25,Reg.xzr,BitVec.add_assoc]
        all_goals rfl
      have last (z : State) :
          instructionObservation st z = ⟨z.pc,(execute st z).pc,z.sp,(execute st z).sp,
            [⟨true,z.readReg64 .x2,8⟩]⟩ := by
        simp [instructionObservation,st,Crypto.ARM64.Imported.dataAccesses,evalAddrMode,
          State.readReg64,State.readReg,MemWidth.bytes,execute]
        all_goals rfl
      have done : execute st (runDecoded first u) = hashReady u := by
        rw [prepare,run_append] at effect
        exact effect
      rw [prepare,Crypto.HMACSHA256.ARM64.decodedEvents_append]
      change decodedEvents first u ++ [instructionObservation st (runDecoded first u)] = _
      rw [last,reg,done]
      have tail : (hashReady u).pc = (runDecoded first u).pc + 4#64 := by
        change u.pc + 28#64 = u.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64
        simp only [BitVec.add_assoc]
        rfl
      rw [tail]
      rfl
    have final : instructionObservation hashCall (hashReady u) =
        ⟨base + 136#64,hashBase base,u.sp,u.sp,[]⟩ := by
      unfold instructionObservation
      rw [site]
      change InstructionObservation.mk _ (execute hashCall (hashReady u)).pc _ (execute hashCall (hashReady u)).sp _ = _
      rw [edge]
      rfl
    rw [trace,dest,final,pc] at path
    simp only [BitVec.add_assoc] at path
    rw [run_append,effect]
    exact path
  · intro e mem
    simp only [hashTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c.fetch 108 (by decide) (base + 108#64 + 4#64) u.sp
    · exact c.fetch 112 (by decide) (base + 112#64 + 4#64) u.sp
    · exact c.fetch 116 (by decide) (base + 116#64 + 4#64) u.sp
    · exact c.fetch 120 (by decide) (base + 120#64 + 4#64) u.sp
    · exact c.fetch 124 (by decide) (base + 124#64 + 4#64) u.sp
    · exact c.fetch 128 (by decide) (base + 128#64 + 4#64) u.sp
    · refine ⟨?_,?_,fun _ h => h.elim,fun _ h => h.elim⟩
      · rintro p (⟨i,hi,rfl⟩ | ⟨a,ha,read,_⟩)
        · exact (c.fetch 132 (by decide) (base + 136#64) u.sp).1 _ (.inl ⟨i,hi,rfl⟩)
        · obtain rfl := List.mem_singleton.mp ha
          contradiction
      · rintro p ⟨a,ha,_,i,hi,rfl⟩
        obtain rfl := List.mem_singleton.mp ha
        exact .inr (.inl (ready.transcript_inside _
          (caller_region_contains_offset _ ready.transcript_valid i (Nat.lt_trans (show i < 8 from hi) (by change 8 < 131240; decide)))))
    · exact c.fetch 136 (by decide) (hashBase base) u.sp

end Crypto.Kzg.ComputeBlobKzgProof.ARM64
