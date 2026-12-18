import Proofs.BlsXmd.ARMRoundHash

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 790000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_sp view_live view_pc view_mem view_scoped code_view)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (Replay localInstruction checkStraightLine_permitted)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion)
open Crypto.Kzg.Challenge.ARM64 (linked_readable)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.ARM64.SHA (PreservedVectors)
open EthLib.Cryptography.Bls.HashToCurve (i2osp)

variable {c : Context} {p : Plan c} {s t u : CPU} {i j n : Nat}
  {site : HashSite} {events : List InstructionObservation} {a : ByteArray}

def clipEvents (pc sp : Address) : List InstructionObservation :=
  [⟨pc,pc+4,sp,sp,[]⟩,⟨pc+4,pc+8,sp,sp,[]⟩,⟨pc+8,pc+12,sp,sp,[]⟩,
   ⟨pc+12,pc+16,sp,sp,[]⟩,⟨pc+16,pc+20,sp,sp,[]⟩,⟨pc+20,pc+24,sp,sp,[]⟩,
   ⟨pc+24,pc+28,sp,sp,[]⟩]

def doneEvents (pc sp last : Address) : List InstructionObservation :=
  [⟨pc,pc+4,sp,sp,[]⟩,⟨pc+4,last,sp,sp,[]⟩]

theorem clip_events (s : CPU) : decodedEvents clip s = clipEvents s.pc s.sp := by
  simp (config := {decide := true}) [clip,constant,cmpReg,plus,sumReg,decodedEvents,
    clipEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubShift,
    execMoveWide,execCondSelect,execAddSubImm,evalAddSub,shiftVal,shift64,
    Arm64.State.readReg,Arm64.State.readReg64,Arm64.State.writeReg,Arm64.State.writeReg64,
    Arm64.State.setPState,RegFile.read,RegFile.write,Arm64.State.advancePC,ConditionHolds,
    addWithCarry64_add,addWithCarry64_sub,BitVec.add_assoc]

theorem done_events (s : CPU) : decodedEvents done s = doneEvents s.pc s.sp (tested s).pc := by
  simp (config := {decide := true}) [done,cmpReg,decodedEvents,doneEvents,instructionObservation,
    dataAccesses,tested,execInstWithSvc,execAddSubShift,evalAddSub,shiftVal,shift64,
    Arm64.State.readReg,Arm64.State.readReg64,Arm64.State.writeReg,Arm64.State.writeReg64,
    Arm64.State.setPState,RegFile.read,Arm64.State.setPC,Arm64.State.advancePC,
    ConditionHolds,carry64_sub_ge,BitVec.add_assoc]
  split <;> exact ⟨rfl,rfl⟩

structure OutputReady (p : Plan c) (s : CPU) (i : Nat) : Prop where
  stable : Stable p s
  material : Material p s.mem
  output : Published p s.mem i
  active : i < rounds p.n
  counter : s.readReg64 .x27 = BitVec.ofNat 64 (i+1)
  position : s.readReg64 .x28 = BitVec.ofNat 64 (written p.n (i+1))
  digest : Holds s.mem (addr p.work.base 40) (sha (p.pre i))
  pc : s.pc = addr c.base 464
  count : s.readReg64 .x12 = BitVec.ofNat 64 (amount p.n i)
  src : s.readReg64 .x11 = addr p.work.base 40
  dest : s.readReg64 .x10 = addr p.uniform.base (24+written p.n i)

theorem Hashed.clip (h : Hashed p s i) (loaded : (c.code .worker).CodeLoaded s.mem) :
    c.Local s (clipEvents (addr c.base 436) p.sp) (clipped s) ∧ Frame p s (clipped s) ∧
    OutputReady p (clipped s) i := by
  have g := h.stable
  have live : (clipped s).status = .Running := g.live
  have path := c.fragment (block_exact c.image).2.2.1 h.pc loaded live (clip_step s) (clip_events s)
  have plain : Plain s (clipped s) := ⟨rfl,rfl,rfl,rfl⟩
  have stable : Stable p (clipped s) := ⟨g.stack,live,g.len,g.work,g.output,g.data,g.rights⟩
  obtain ⟨count,dest,src,pos⟩ := clip_progress s p.n i p.length h.active g.len h.position
  rw [h.pc,g.stack] at path
  refine ⟨path,plain.unchanged rfl,stable,h.material,h.output,h.active,h.counter,pos,h.digest,
    ?_,count,?_,?_⟩
  · change s.pc+28#64 = _
    rw [h.pc,addr,BitVec.add_assoc];rfl
  · rw [src,g.work,Plan.buf,addr,BitVec.add_assoc];rfl
  · rw [dest,g.output,Plan.out,addr_add]

theorem amount_size (p : Plan c) (i : Nat) :
    ((sha (p.pre i)).extract 0 (amount p.n i)).size = amount p.n i := by
  rw [ByteArray.size_extract,hash_size]
  unfold amount
  omega

theorem OutputReady.args (h : OutputReady p s i) : CopyArgs false s (amount p.n i) := by
  have len : amount p.n i ≤ 32 := Nat.min_le_right _ _
  have cap := p.capacity
  have room := p.bound
  have size : written p.n i + amount p.n i ≤ p.n := by
    rw [← copy_count];exact Nat.min_le_left _ _
  have src := regionSlice_inside p.work 40 (amount p.n i) p.window.valid (by omega)
  have dst := regionSlice_inside p.uniform (24+written p.n i) (amount p.n i) p.valid (by omega)
  exact Protected.copy h.stable.rights p.window.valid p.valid
    (fun q x => .inr (p.window.workHeld q x)) p.outputHeld h.src h.dest h.count
    (by omega) (by omega) (by omega) (fun q g => p.separate q ⟨dst q g.2,src q g.1⟩)

#print axioms clip_events
#print axioms done_events
#print axioms Hashed.clip
#print axioms amount_size
#print axioms OutputReady.args

end Crypto.BlsXmd.ARM64
