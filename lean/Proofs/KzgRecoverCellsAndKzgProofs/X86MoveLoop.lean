import Proofs.KzgRecoverCellsAndKzgProofs.X86MoveOps

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Move
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed)
open Transform (Keep Log)
open Crypto.X86_64 (byteView byteView_read DataByte)
open Crypto.HMACSHA256.X86_64 (copySteps copyEvents copy_done copy_done_register)
open Transfer (Copied Fits)

variable {c : Context} {site : Site} {p q : Address} {n : Nat} {s t : Cpu}

def trace (site : Site) (c : Context) (p q : Address) (n : Nat) :=
  copyEvents (c.base + BitVec.ofNat 64 site.loop) p q n

structure Rights (c : Context) (p q : Address) (n : Nat) (s : Cpu) : Prop where
  fetch : ∀ a, DataByte ⟨false,s.rip,2⟩ a → canonical a = true ∧ c.auth.executable a
  read : ∀ j < n, canonical (p + BitVec.ofNat 64 j) = true ∧ c.auth.readable (p + BitVec.ofNat 64 j)
  write : ∀ j < n, canonical (q + BitVec.ofNat 64 j) = true ∧ c.auth.writable (q + BitVec.ofNat 64 j)

structure Cursor (site : Site) (c : Context) (p q : Address) (n : Nat) (s : Cpu) : Prop where
  pc : s.rip = c.base + BitVec.ofNat 64 site.loop
  image : Installed c s
  live : s.ms = none
  forward : s.flags.df = false
  count : s.regs.get .rcx = BitVec.ofNat 64 n
  src : s.regs.get .rsi = p
  dst : s.regs.get .rdi = q

structure Result (site : Site) (c : Context) (p q : Address) (n : Nat) (s : Cpu)
    (log : Log) (t : Cpu) : Prop where
  path : Path c s log t
  keep : Keep s t
  index : t.regs.get .rdx = s.regs.get .rdx
  data : Copied p q n (byteView s.mem) (byteView t.mem)
  pc : t.rip = c.base + site.after
  length : log.length = n+1
  forward : t.flags.df = false

theorem Cursor.complete (h : Cursor site c p q n s) (ok : Fits p q n) (g : Rights c p q n s) :
    Result site c p q n s (trace site c p q n) (copySteps s (n+1)) := by
  have sep := ok.apart
  rw [← h.src,← h.dst] at sep
  have path := copy_fetched ok.limit s (linked site c.adx) (by cases site <;> decide) h.pc
    c.text h.image g.fetch h.live h.forward h.count sep
    (by rw [h.src]; exact g.read) (by rw [h.dst]; exact g.write)
  rw [h.pc,h.src,h.dst] at path
  obtain ⟨pc,live,flags,bytes,frame⟩ := copy_done s n h.live h.forward h.count ok.limit sep
  have reg := copy_done_register s n h.live h.forward h.count ok.limit sep
  refine ⟨path,?_,reg _ (by decide) (by decide) (by decide),⟨?_,?_⟩,?_,?_,by rw [flags,h.forward]⟩
  · unfold Keep
    refine ⟨?_,?_,?_,?_,?_,?_,?_,live.trans h.live.symm⟩
    all_goals exact reg _ (by decide) (by decide) (by decide)
  · intro a far
    rw [h.dst] at frame
    exact congrArg (fun b => some (none,b)) (frame a far)
  · intro i lt
    rw [← h.dst,← h.src,byteView_read,byteView_read]
    exact bytes i lt
  · rw [pc,h.pc,BitVec.add_assoc]
    rfl
  · simp [trace,copyEvents]

theorem Cursor.paired (h : Cursor site c p q n s) (g : Cursor site c p q n t)
    (ok : Fits p q n) (a : Rights c p q n s) (b : Rights c p q n t) :
    ∃ log m k, Result site c p q n s log m ∧ Result site c p q n t log k :=
  ⟨_,_,_,h.complete ok a,g.complete ok b⟩

#print axioms Cursor.complete
#print axioms Cursor.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Move
