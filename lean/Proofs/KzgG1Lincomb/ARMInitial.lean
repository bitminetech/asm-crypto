import Proofs.KzgG1Lincomb.ARMReady
import Proofs.KzgG1Lincomb.ARMAdvance

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {s t : State} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


variable {c : Context}

def startOff (r : Request) := if r.size < required r.n then 536 else 76

structure Initialized (c : Context) (s : State) : Prop where
  live : Live s
  memory : view s = savedMemory c.entry
  pc : s.pc = c.base + word (startOff c.req)
  stack : s.sp = c.frame.low
  result : s.readReg64 .x19 = c.req.result
  points : s.readReg64 .x20 = c.req.points
  count : s.readReg64 .x21 = word c.req.n
  buf : s.readReg64 .x22 = c.req.work + 8#64
  temp : s.readReg64 .x23 = c.req.temp.base
  scalar : s.readReg64 .x1 = c.req.scalars
  status : s.readReg64 .x0 = 1#64

private theorem space_word (r : Request) :
    37160#64 + (word r.n <<< 5) = word (required r.n) := by
  rw [Session.cursor_shift,word,word,show required r.n = 37160 + 32*r.n by unfold required;omega,
    BitVec.ofNat_add]

private theorem temp_word (r : Request) :
    r.work + (8#64 + (word r.n <<< 5)) = r.temp.base := by
  rw [Session.cursor_shift,Request.temp,Request.space,Crypto.HMACSHA256.regionSlice,
    Request.scratch,Nat.mul_zero,Nat.add_zero,BitVec.ofNat_add]
  <;> rfl

theorem initial_effect (h : Ready c c.entry) (alive : Live c.entry)
    (input : c.req.Inputs (view c.entry)) : Initialized c (captured c) := by
  have countRead := (h.headers input).1
  have workRead := (h.headers input).2
  have limit : required c.req.n < 2^64 := by
    have := h.layout.valid.fit
    unfold required;omega
  have cmp := Session.word_lt h.layout.valid.extent limit
  let u := Crypto.HMACSHA256.ARM64.enteredState c.entry 96#64
  have cap : captured c = runDecoded pointers u := by
    rw [captured,capture_bytes,Crypto.Poly1305.ARM64.run_append,
      Crypto.HMACSHA256.ARM64.enter_code _ _ h.stackAligned h.frameAligned h.saveWrite]
  obtain ⟨live,mem,loc,stack,result,points,count,buf,temp,scalar,status⟩ :=
    pointer_effect u h.countRead h.workRead
  have cm : u.mem.read64 (u.readReg64 .x2) = word c.req.n := countRead
  have wm : u.mem.read64 (u.readReg64 .x3) = word c.req.size := workRead
  have pc : u.pc = c.base + 28#64 := rfl
  rw [cap]
  refine ⟨live.trans alive,mem,?_,stack,result,points,count.trans cm,buf,?_,scalar,status⟩
  · rw [loc,pc,cm,wm,space_word,startOff]
    simp only [cmp]
    split <;> rw [BitVec.add_assoc] <;> rfl
  · rw [temp,cm]; exact temp_word c.req

#print axioms initial_effect
end Crypto.Kzg.G1Lincomb.ARM64
