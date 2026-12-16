import Proofs.KzgFft.X86Locals
import Proofs.KzgFft.X86Phase

namespace Crypto.Kzg.Fft.X86_64
open Crypto.Kzg.BatchInverse (Outside load_same scaled slot)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 read64_write64)
open X86

variable {c : Context} {s t : Cpu} {i j : Nat}

theorem read_before (l : Layout c.req c.frame) (a : Space c i) (b : Space c j)
    (lt : i+8 ≤ j) (fit : j ≤ 48) (m : Arm64.Memory) (v : Val) :
    (m.write64 (cell c j).base v).read64 (cell c i).base = m.read64 (cell c i).base := by
  have sep : (cell c i).Disjoint (cell c j) :=
    l.good.separate (72 + i) 8 (72 + j) 8 (by omega) (by change 72 + j+8 ≤ 208;omega)
  simpa using load_same (cell c i) a.valid 0 (by change 0+8 ≤ 8;decide)
    (fun p hp => b.write m v p (fun hit => sep p ⟨hp,hit⟩))

theorem record_ok (l : Layout c.req c.frame) (a : Registers c s) (b : Registers c t)
    (e : t.mem = record s (BitVec.ofNat 64 i) (BitVec.ofNat 64 j)) :
    Preserved c.req c.frame (view s) (view t) ∧ Outside c.frame.area (view s) (view t) ∧
    localWord t 32 = localWord s 32 ∧ localWord t 40 = (slot c.req.state i).base ∧
    localWord t 48 = (slot c.req.state j).base := by
  have z := space l (d := 32) (by decide) (by decide)
  have x := space l (d := 40) (by decide) (by decide)
  have y := space l (d := 48) (by decide) (by decide)
  have out : view t = ((view s).write64 (cell c 40).base (slot c.req.state i).base).write64
      (cell c 48).base (slot c.req.state j).base := by
    simp only [view,e,record,a.stack,a.vals,byteView_write64,scaled,cell_eq,slot,regionSlice,Request.state]
    rw [BitVec.add_comm _ c.req.vals,BitVec.add_comm (BitVec.ofNat 64 (32*j)) c.req.vals]
  rw [a.word,b.word,b.word,b.word,out]
  refine ⟨(x.preserves _ _).trans (y.preserves _ _),(x.local _ _).trans (y.local _ _),?_,?_,?_⟩
  · rw [read_before l z y (by decide) (by decide),read_before l z x (by decide) (by decide)]
  · rw [read_before l x y (by decide) (by decide),view,← byteView_write64,← byteView_read64,read64_write64]
  · rw [view,← byteView_write64,← byteView_write64,← byteView_read64,read64_write64]

#print axioms record_ok
end Crypto.Kzg.Fft.X86_64
