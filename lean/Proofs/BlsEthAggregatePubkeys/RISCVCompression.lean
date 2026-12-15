import Proofs.BlsEthAggregatePubkeys.RISCVWalk

namespace Crypto.BlsEthAggregatePubkeys.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.BlsKeyValidatePoint.RISCV64 (restrictSchedule)
open Crypto.BlsKeyValidate.RISCV64 (shifted)
open Crypto.BlsG1Compress.RISCV64 (Caller scope SerialPath clip realize_ambient physical_compression)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsSkToPk.RISCV64 (held_compress)
local notation "BCEvents" => Crypto.BlsG1Compress.RISCV64.Events
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

variable {s b : Session} {t u : Position}

theorem AtCompress.exclude (h : AtCompress s t) (p : Addr) (hit : (slots s.cpu).Contains p) :
    ¬(scope (compressBase s.cpu.pc) t.cpu).exclusive p := by
  have fit : 3408+112 ≤ (layoutAt s.cpu).bytes := by change _ ≤ 3520;decide
  rintro (x|x)
  · rw [h.parts.2.2] at x
    exact s.res.noAlias p ⟨x,s.saved_inside p hit⟩
  · rw [h.parts.1] at x
    rw [← s.saved_eq] at hit
    exact s.res.good.separate 1664 1600 _ _ (by decide) fit p ⟨x,hit⟩

def context (h : AtCompress s t) (env : EnvironmentEvents s) :
    (compressionCaller h).Environment where
  schedule := restrictSchedule (shifted s.sched t.tick) h.protected
  event k := env.event (t.tick+k)
  permitted k a := by
    obtain ⟨read,write,free,perm⟩ := env.permitted (t.tick+k) a
    exact ⟨fun p x => read _ (h.exclusive p x),fun p x => write _ (h.protected p x),
      fun p x => free _ (h.protected p x),fun p x => perm _ (h.protected p x)⟩
  machine := t.machine
  board := h.active.board
  initial := h.active.state
  ram p x := s.res.ram p (h.protected p x)

def Value (s t : CPU) := ∀ bytes, reference (list s) = .ok bytes →
  (readLimbs t.mem (s.reg 11#5)).bytes = bytes

structure Compressed (s : Session) (t : Position) : Prop where
  pc : t.cpu.pc = s.cpu.pc + 46#64
  stack : t.cpu.reg 2#5 = (layoutAt s.cpu).low
  saved : Saved s t
  ok : status (list s.cpu) = 0#64
  value : Value s.cpu t.cpu

theorem compression_step (h : AtCompress s t) (env : EnvironmentEvents s) {parts : BCEvents} {x y z : CPU}
    (run : SerialPath (clip (compressionCaller h)) parts x y z) :
    ∃ u, Track s t parts.all u ∧ Compressed s u := by
  let ctx := context h env
  obtain ⟨out,sched,result⟩ := realize_ambient (compressionCaller h) ctx run
  have hold := held_compress (ctx:=ctx) (env:=shifted s.sched t.tick) h.protected rfl sched.1
  have rights (i) (hi : i ∈ parts.all) (a) (ha : a ∈ i) :
      CallAccess (scope (compressBase s.cpu.pc) t.cpu) (memoryEvent a) := run.borrowed i hi a ha
  have full (i) (hi : i ∈ parts.all) (a) (ha : a ∈ i) : CallAccess (sc s.cpu) (memoryEvent a) := by
    obtain ⟨read,write,rest⟩ := rights i hi a ha
    exact ⟨fun p x => h.protected p (read p x),fun p x => h.exclusive p (write p x),rest⟩
  obtain ⟨n,actual,agrees,system⟩ := physical_compression sched.1
  refine ⟨⟨out,n,t.tick+parts.all.length⟩,⟨.compression (compressionCaller h) ctx rfl rfl h.protected rfl actual rfl,
    agrees,system,result.fixed _ (by simp),result.fixed _ (by simp),?_,full⟩,
    result.pc.trans h.link,result.stack.trans h.stack,?_,h.ok,?_⟩
  · exact fun p hp no => hold p hp (fun i hi a ha w => no ((full i hi a ha).2.1 p w))
  · intro p hit
    exact (hold p (.inr (.inl (s.saved_inside p hit))) (fun i hi a ha w =>
      h.exclude p hit ((rights i hi a ha).2.1 p w))).trans (h.saved _ hit)
  · intro bytes eq
    have val := result.bytes
    change (readLimbs out.mem (t.cpu.reg 11#5)).bytes = _ at val
    rw [h.output] at val
    exact val.trans (Except.ok.inj (h.value.symm.trans eq))

end Crypto.BlsEthAggregatePubkeys.RISCV64
