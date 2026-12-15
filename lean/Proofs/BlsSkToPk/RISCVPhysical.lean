import Proofs.BlsSkToPk.RISCVExit

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (view restricted_scope)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
variable {base : Addr} {s t u : CPU}
open Crypto.BlsG1Compress.RISCV64 (Caller scope point clip SerialPath AmbientResult)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
local notation "BCFrame" => Crypto.BlsG1Compress.RISCV64.frame
local notation "BCOut" => Crypto.BlsG1Compress.RISCV64.output
local notation "BCEvents" => Crypto.BlsG1Compress.RISCV64.Events

structure Ready (s t : CPU) : Prop where
  sub : subScope (compressBase s.pc) t (scopeAt s)
  ok : accepted (key s) = true
  reference_eq : reference (key s) = some (BlsG1Compress.reference (point t))
  stack : t.reg 2#5 = (layoutAt s).low
  input : t.reg 10#5 = (layoutAt s).low + 176#64
  output : t.reg 11#5 = s.reg 11#5
  link : t.reg 1#5 = s.pc + 130#64
  saved : Saved s t

theorem ready (r : Resources s) (h : AtCompress s t) (ok : accepted (key s) = true)
    {e} (run : Replay (imagesAt s) s e t) (v : Visible (scopeAt s) t u) :
    ∃ c : Caller (compressBase s.pc), c.cpu = u ∧ Ready s u := by
  let c := compressionCaller r h ok run
  obtain ⟨held,inputHeld⟩ := contained r h
  have val : BlsG1Double.pointValue u.mem (u.reg 10#5) = BlsG1Double.coordinates (product (key s)) := by
    rw [← v.reg, ← v.point (t.reg 10#5) c.inputWindow.extent inputHeld]
    exact h.value
  obtain ⟨valid,res⟩ := compress_product val ok
  rw [← point_read] at valid res
  refine ⟨physicalCaller c v held valid,rfl,?_,ok,res,(v.reg _).symm.trans h.stack,
    (v.reg _).symm.trans h.input,(v.reg _).symm.trans h.output,(v.reg _).symm.trans h.link,?_⟩
  · unfold subScope
    rw [scope_move _ v]
    exact held
  · intro p hit
    exact (v.owned p (.inl (r.savedInside p hit))).symm.trans (h.saved p hit)

theorem Ready.exclude (h : Ready s t) (r : Resources s) (p) (hit : (layoutAt s).savedArea.Contains p) :
    ¬(scope (compressBase s.pc) t).exclusive p := by
  rintro (out|stack)
  · rw [BlsG1Compress.RISCV64.output,h.output] at out
    exact r.outputAway _ out (.inr (r.savedInside _ hit))
  · rw [BlsG1Compress.RISCV64.frame,h.stack,← compress_area] at stack
    exact (r.good.separate 448 1600 2368 112 (by decide) (by change _ ≤ 2480;decide)) p ⟨stack,hit⟩

def shifted {P : Addr → Prop} (env : MemorySchedule P) (offset : Nat) : MemorySchedule P :=
  ⟨fun tick => env.advance (offset + tick), fun tick => env.preserves (offset + tick)⟩

variable {m : Machine}

def context (r : Resources s) (c : Caller (compressBase s.pc)) (h : Ready s c.cpu)
    (env : MemorySchedule (scopeAt s).protected) (tick : Nat)
    (event : Nat → CPU → AccessEvent)
    (permitted : ∀ k a, EnvironmentAccess (scopeAt s) (event k a))
    (live : Running s c.cpu m) : c.Environment where
  schedule := restrictSchedule (shifted env tick) h.sub.1
  event k := event (tick+k)
  permitted k a := by
    obtain ⟨read,write,free,perm⟩ := permitted (tick+k) a
    exact ⟨fun p x => read _ (h.sub.2 p x),fun p x => write _ (h.sub.1 p x),
      fun p x => free _ (h.sub.1 p x),fun p x => perm _ (h.sub.1 p x)⟩
  machine := m
  board := live.board
  initial := live.agree
  ram p x := r.ram p (h.sub.1 p x)

end Crypto.BlsSkToPk.RISCV64
