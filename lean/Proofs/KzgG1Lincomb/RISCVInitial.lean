import Proofs.KzgG1Lincomb.RISCVReady
import Proofs.KzgG1Lincomb.RISCVAdvance

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)

variable {s t : CPU} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


variable {c : Context}

def startOff (r : Request) := if r.size < required r.n then 506 else 66

structure Initialized (c : Context) (s : CPU) : Prop where
  live : Live s
  memory : view s = savedMemory c.entry
  pc : s.pc = c.base + word (startOff c.req)
  stack : s.reg 2#5 = c.frame.low
  result : s.reg 9#5 = c.req.result
  points : s.reg 18#5 = c.req.points
  count : s.reg 19#5 = word c.req.n
  buf : s.reg 20#5 = c.req.work + 8#64
  temp : s.reg 21#5 = c.req.temp.base
  scalar : s.reg 11#5 = c.req.scalars
  status : s.reg 10#5 = 1#64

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
  let u := saved c.entry
  have cap : captured c = execute pointers u := by
    rw [captured,capture_bytes]
    simp only [execute,saved,u,List.foldl_append]
  have save : SavedFrame c.entry u := save_effect c.entry
  obtain ⟨mem,loc,stack,result,points,count,buf,temp,scalar,status⟩ := pointer_effect u
  have cm : u.mem.read64 (u.reg 12#5) = word c.req.n := by rw [save.shared];exact countRead
  have wm : u.mem.read64 (u.reg 13#5) = word c.req.size := by rw [save.dest];exact workRead
  rw [cap]
  refine ⟨trivial,mem,?_,stack.trans save.stack,result.trans save.result,points.trans save.input,
    count.trans cm,by rw [buf,save.dest];rfl,?_,scalar.trans save.output,status⟩
  · rw [loc,save.pc,cm,wm,space_word,startOff]
    simp only [cmp]
    split <;> rw [BitVec.add_assoc] <;> rfl
  · rw [temp,cm,save.dest]; exact temp_word c.req

#print axioms initial_effect
end Crypto.Kzg.G1Lincomb.RISCV64
