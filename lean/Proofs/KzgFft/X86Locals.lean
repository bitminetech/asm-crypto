import Proofs.KzgFft.X86Step

namespace Crypto.Kzg.Fft.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack FieldCall Outside load_same flip_disjoint slot)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 read64_write64)
open X86

def cell (c : Context) (d : Nat) := c.frame.part (72+d) 8
def localWord (s : Cpu) (d : Nat) := s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 d)

theorem cell_eq (c : Context) (d : Nat) :
    cell c d = ⟨c.frame.low + BitVec.ofNat 64 d,8⟩ := c.frame.base d 8

variable {c : Context} {s t : Cpu} {d : Nat} {i : Coords} {op : Field}
  {v : EthLib.Cryptography.Bls.Fr}

structure Space (c : Context) (d : Nat) : Prop where
  valid : (cell c d).Valid
  inside : ∀ p, (cell c d).Contains p → c.frame.area.Contains p
  above : c.frame.callee.Disjoint (cell c d)
  saved : (cell c d).Disjoint c.frame.savedArea
  tmp : (temp c.frame).Disjoint (cell c d)
  sum : (acc c.frame).Disjoint (cell c d)

theorem space (l : Layout c.req c.frame) (lo : 32 ≤ d) (hi : d ≤ 48) : Space c d := by
  have g := l.good
  have fits : 72+d+8 ≤ c.frame.bytes := by change 72+d+8 ≤ 208;omega
  refine ⟨g.extent _ _ fits,g.inside _ _ fits,g.separate 0 72 _ _ (by omega) fits,
    g.separate _ _ 160 48 (by omega) (by change 160+48 ≤ 208;decide),?_,?_⟩
  · rw [temp_eq]
    exact g.separate 72 32 _ _ (by omega) fits
  · rw [acc_eq]
    exact flip_disjoint (g.separate (72+d) 8 128 32 (by omega) (by change 128+32 ≤ 208;decide))

theorem Space.away (z : Space c d) (l : Layout c.req c.frame) (hi : op.Legal i c.req.n) :
    (op.dest c.req c.frame i).Disjoint (cell c d) := by
  cases op with
  | scale | mul => exact z.tmp
  | double | add => exact z.sum
  | sub =>
    change i.Valid c.req.n at hi
    exact fun p hp => l.apart p (.inr (l.valid.dataSlot hi.hi p hp.1)) (z.inside p hp.2)

theorem Registers.word (r : Registers c s) (d : Nat) :
    localWord s d = (view s).read64 (cell c d).base := by
  rw [localWord,view,byteView_read64,r.stack,cell_eq]

theorem Space.keep (z : Space c d) (a : Registers c s) (b : Registers c t)
    (same : ∀ p, (cell c d).Contains p → (view t).cells p = (view s).cells p) :
    localWord t d = localWord s d := by
  rw [a.word,b.word]
  simpa using load_same (cell c d) z.valid 0 (by change 0+8 ≤ 8;decide) same

theorem Space.field (z : Space c d) (l : Layout c.req c.frame) (hi : op.Legal i c.req.n)
    (a : Registers c s) (b : Registers c t)
    (call : FieldCall c.frame (op.dest c.req c.frame i) (view s) (view t) v) :
    localWord t d = localWord s d :=
  z.keep a b fun p hp => call.unchanged p (fun h => z.above p ⟨h,hp⟩)
    (fun h => z.away l hi p ⟨h,hp⟩)

theorem Space.write (z : Space c d) (m : Arm64.Memory) (w : Address) :
    Outside (cell c d) m (m.write64 (cell c d).base w) := by
  intro p hp
  exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _
    (Crypto.ARM64.Imported.caller_outside_delta _ z.valid p hp)

theorem Space.local (z : Space c d) (m : Arm64.Memory) (w : Address) :
    Outside c.frame.area m (m.write64 (cell c d).base w) :=
  (z.write m w).widen z.inside

theorem Space.preserves (z : Space c d) (m : Arm64.Memory) (w : Address) :
    Preserved c.req c.frame m (m.write64 (cell c d).base w) :=
  Preserved.stack (z.write m w) z.inside z.saved

theorem assigned (a : Registers c s) (b : Registers c t) (d : Nat) (w : Address)
    (e : view t = (view s).write64 (cell c d).base w) : localWord t d = w := by
  rw [b.word,e,view,← byteView_write64,← byteView_read64,read64_write64]

end Crypto.Kzg.Fft.X86_64
