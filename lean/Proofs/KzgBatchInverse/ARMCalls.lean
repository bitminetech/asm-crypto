import Proofs.KzgBatchInverse.ARMArgs

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse.Image
set_option maxRecDepth 25000
set_option maxHeartbeats 4500000

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

def receiver (base : Address) (c : Site) := base + BitVec.ofInt 64 (delta c)
def link (base : Address) (c : Site) := base + BitVec.ofNat 64 (site c + 4)

theorem position (c : Site) : startPC c + argSize c = site c := by cases c <;> rfl

def entered (c : Site) (s : State) := execute (callAt (site c) (delta c)) (prepared c s)

theorem invoke (c : Site) (s : State) :
    runDecoded (arguments c ++ callCode c) s = entered c s := by
  rw [Crypto.Poly1305.ARM64.run_append,prepare_effect,call_bytes];rfl

structure Entered (base : Address) (c : Site) (s t : State) : Prop where
  pc : t.pc = receiver base c
  stack : t.sp = s.sp
  first : t.readReg64 .x0 = c.first (s.sp) (s.readReg64 .x24)
  second : t.readReg64 .x1 = c.second (s.sp) (s.readReg64 .x23)
  third : t.readReg64 .x2 = c.third (s.sp) (s.readReg64 .x2)
  dest : t.readReg64 .x19 = s.readReg64 .x19
  source : t.readReg64 .x20 = s.readReg64 .x20
  count : t.readReg64 .x21 = s.readReg64 .x21
  index : t.readReg64 .x22 = s.readReg64 .x22
  input : t.readReg64 .x23 = s.readReg64 .x23
  output : t.readReg64 .x24 = s.readReg64 .x24
  returnPC : t.readReg64 .lr = link base c
  mem : t.mem = s.mem
  live : t.status = s.status

theorem entered_effect (base : Address) (c : Site) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (startPC c)) :
    Entered base c s (entered c s) := by
  cases c <;> simp only [startPC] at pc <;> constructor <;>
    simp (config := {decide := true}) [entered,receiver,link,site,delta,prepared,
      Site.first,Site.second,Site.third,argSize,
      callAt,arm64MulDelta,arm64InverseDelta,Crypto.Poly1305.ARM64.call_state,
      State.readReg64,State.writeReg64,State.setPC,RegFile.read,RegFile.write,pc,BitVec.add_assoc]

end Crypto.Kzg.BatchInverse.ARM64
