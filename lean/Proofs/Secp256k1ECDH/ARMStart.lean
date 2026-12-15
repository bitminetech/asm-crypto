import Proofs.Secp256k1ECDH.ARMAffineResources

namespace Crypto.Secp256k1.ECDH.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation addWithCarry64_add)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (callerEnter routineImage checkStraightLine)
open Crypto.Secp256k1.PointDouble.ARM64 (move)
open Crypto.ChaCha20.ARM64 (execute)

set_option maxRecDepth 25000
set_option maxHeartbeats 3200000

def pointerCode : List Instr :=
  [move .x21 .x0, move .x19 .x1, move .x20 .x2, .addSubImm .W64 .ADD .x1 .sp 32 false,
   move .x0 .x21]
def loadJump : Instr := .bl 2524#64
def beforeLoad (s : State) := runDecoded pointerCode (framed s)
def loadStart (s : State) := execute loadJump (beforeLoad s)
def startEvents (s : State) := (decodedEvents (callerEnter 288) s ++
  decodedEvents pointerCode (framed s)) ++ [instructionObservation loadJump (beforeLoad s)]

structure Args (s t : State) : Prop where
  pc : t.pc = s.pc + 20#64
  input : t.readReg64 .x19 = s.readReg64 .x1
  output : t.readReg64 .x20 = s.readReg64 .x2
  peer : t.readReg64 .x0 = s.readReg64 .x0
  target : t.readReg64 .x1 = s.sp + 32#64
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = s.status

set_option linter.unusedSimpArgs false in
theorem pointer_effect (s : State) : Args s (runDecoded pointerCode s) := by
  constructor <;> simp (config := {decide := true}) [pointerCode, move, runDecoded, execInstWithSvc,
    evalLogical, shiftVal, shift64, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    State.advancePC, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.x19, Reg.x20, Reg.x21,
    Reg.xzr, BitVec.add_assoc, execAddSubImm, evalAddSub, addWithCarry64_add]

structure LoadStarted (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = liftBase base
  link : t.readReg64 .lr = base + 56#64
  input : t.readReg64 .x19 = s.readReg64 .x1
  output : t.readReg64 .x20 = s.readReg64 .x2
  peer : t.readReg64 .x0 = s.readReg64 .x0
  target : t.readReg64 .x1 = s.sp - 384#64 + 32#64
  stack : t.sp = s.sp - 384#64
  memory : t.mem = (framed s).mem
  live : t.status = .Running

theorem pointed {base : BitVec 64} {s : State} (c : Initial base s) :
    (beforeLoad s).pc = base + 52#64 ∧ (beforeLoad s).status = .Running := by
  have a := pointer_effect (framed s)
  have f := framed_effect c
  exact ⟨by rw [beforeLoad,a.pc,f.pc,c.pc,BitVec.add_assoc]; rfl, a.live.trans (f.live.trans c.live)⟩

private theorem load_started_aux {base : BitVec 64} {s t u : State}
    (a : Args t u) (f : Framed s t) (pc : u.pc = base + 52#64)
    (live : u.status = .Running) (mem : t.mem = (framed s).mem) :
    LoadStarted base s (execute loadJump u) := by
  constructor
  · change u.pc + 2524#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  · change u.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  · exact a.input.trans f.output
  · exact a.output.trans f.shared
  · exact a.peer.trans f.input
  · exact a.target.trans (congrArg (· + 32#64) f.stack)
  · exact a.stack.trans f.stack
  · exact a.memory.trans mem
  · exact live

theorem load_started {base : BitVec 64} {s : State} (c : Initial base s) :
    LoadStarted base s (loadStart s) :=
  load_started_aux (pointer_effect (framed s)) (framed_effect c) (pointed c).1 (pointed c).2 rfl

theorem start_replay {base : BitVec 64} {s : State} (c : Initial base s) :
    LinkedExecution (imagesAt base) s (startEvents s) (loadStart s) := by
  have f := framed_effect c
  have st : LinkedExecution (imagesAt base) s (decodedEvents (callerEnter 288) s) (framed s) :=
    fragment (off := 0) (by decide +kernel) (by simpa using c.pc) (c.loaded .main) (f.live.trans c.live)
  have args : LinkedExecution (imagesAt base) (framed s) (decodedEvents pointerCode (framed s)) (beforeLoad s) :=
    fragment (off := 32) (by decide +kernel) (by rw [f.pc,c.pc])
      (st.keeps_code (c.loaded .main)) (pointed c).2
  have done := st.append args
  exact done.append (site (off := 52) (op := loadJump) (by decide +kernel) (pointed c).1
    (by decide) (done.keeps_code (c.loaded .main)) (.call _) (pointed c).2 (load_started c).live)

end Crypto.Secp256k1.ECDH.ARM64
