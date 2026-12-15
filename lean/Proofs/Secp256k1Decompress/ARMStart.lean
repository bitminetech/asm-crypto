import Proofs.Secp256k1Decompress.ARMBlock

namespace Crypto.Secp256k1.Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 1300000

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Arm64
open Crypto.Poly1305.ARM64 (checkStraightLine run_append)

def prologue := enter ++ setup
def dispatch (s : State) := runDecoded prologue s

structure Setup (s t : State) : Prop where
  output : t.readReg64 .x20 = s.readReg64 .x1
  input : t.readReg64 .x0 = s.readReg64 .x0
  target : t.readReg64 .x1 = s.sp
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  pc : t.pc = s.pc + 16#64
  live : t.status = s.status

set_option linter.unusedSimpArgs false in
theorem setup_effect (s : State) : Setup s (runDecoded setup s) := by
  constructor <;> simp (config := {decide := true}) [setup, move, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, Crypto.ARM64.Imported.addWithCarry64_add,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
    Reg.x0, Reg.x1, Reg.x19, Reg.x20, Reg.x28, Reg.xzr, State.advancePC, evalLogical, shiftVal, shift64, BitVec.add_assoc]

theorem Invocation.dispatched {base : BitVec 64} {s : State} (c : Invocation base s) : Setup (opened s) (dispatch s) := by
  unfold dispatch prologue
  rw [run_append]
  exact setup_effect (opened s)

theorem prologue_checked : checkStraightLine wrapperImage 0 prologue = true := by decide +kernel

def startTrace (s : State) := decodedEvents prologue s

theorem Invocation.start_path {base : BitVec 64} {s : State} (c : Invocation base s) :
    LinkedExecution (imagesAt base) s (startTrace s) (dispatch s) := by
  have pc : s.pc = base + BitVec.ofNat 64 0 := by rw [c.start]; simp
  exact c.block (.nil _ c.live) prologue_checked pc (c.dispatched.live.trans c.saved.live)

end Crypto.Secp256k1.Decompress.ARM64
