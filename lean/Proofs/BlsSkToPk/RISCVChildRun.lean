import Proofs.BlsSkToPk.RISCVCompression
import Proofs.BlsSkToPk.RISCVPhysical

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

open Crypto.BlsG1Compress.RISCV64 (AmbientSailExecution realize_ambient)
variable {m n : Machine} {e : Events}

def Compression (s : CPU) (env : MemorySchedule (scopeAt s).protected) (tick : Nat)
    (m : Machine) (t : CPU) (e : Events) (n : Machine) (u : CPU) :=
  ∃ (c : Caller (compressBase s.pc)) (sub : subScope (compressBase s.pc) c.cpu (scopeAt s))
    (ctx : c.Environment), c.cpu = t ∧ ctx.machine = m ∧
    ctx.schedule = restrictSchedule (shifted env tick) sub.1 ∧
    BlsG1Compress.RISCV64.PhysicalCompression ctx e u n

def Value (s t : CPU) := ∀ bytes, reference (key s) = some bytes →
  (readLimbs t.mem (s.reg 11#5)).bytes = bytes

structure Compressed (s : CPU) (env : MemorySchedule (scopeAt s).protected) (tick : Nat)
    (m : Machine) (t : CPU) (e : Events) (n : Machine) (u : CPU) : Prop where
  path : Compression s env tick m t e n u
  running : Running s u n
  system : SystemRegistersAgree m n
  rights : Rights s e
  frame : Frame s t u
  gp : u.reg 3#5 = t.reg 3#5
  tp : u.reg 4#5 = t.reg 4#5
  site : ReturnSite s u
  value : Value s u

theorem compression_step (r : Resources s) (c : Caller (compressBase s.pc)) (h : Ready s c.cpu)
    (env : MemorySchedule (scopeAt s).protected) (tick : Nat)
    (event : Nat → CPU → AccessEvent)
    (permitted : ∀ k a, EnvironmentAccess (scopeAt s) (event k a))
    (live : Running s c.cpu m) {parts : BCEvents} {x y z : CPU}
    (run : SerialPath (clip c) parts x y z) :
    ∃ n u, Compressed s env tick m c.cpu parts.all n u := by
  let ctx := context r c h env tick event permitted live
  obtain ⟨out,sched,result⟩ := realize_ambient c ctx run
  have hold := held_compress (ctx:=ctx) (env:=shifted env tick) h.sub.1 rfl sched.1
  have rights (i) (hi : i ∈ parts.all) (a) (ha : a ∈ i) :
      CallAccess (scope (compressBase s.pc) c.cpu) (memoryEvent a) := run.borrowed i hi a ha
  have rights' : Rights s parts.all := by
    intro i hi a ha
    obtain ⟨read,write,rest⟩ := rights i hi a ha
    exact ⟨fun p x => h.sub.1 _ (read p x),fun p x => h.sub.2 _ (write p x),rest⟩
  have frame : Frame s c.cpu out := fun p hp no =>
    hold p hp (fun i hi a ha w => no ((rights' i hi a ha).2.1 p w))
  have saved : Saved s out := by
    intro p hit
    exact (hold p (.inr (.inl (r.savedInside p hit))) (fun i hi a ha w =>
      h.exclude r p hit ((rights i hi a ha).2.1 p w))).trans (h.saved _ hit)
  obtain ⟨n,actual,agrees,system⟩ := BlsG1Compress.RISCV64.physical_compression sched.1
  have sys : SystemRegistersAgree m n := system
  refine ⟨n,out,⟨c,h.sub,ctx,rfl,rfl,rfl,actual⟩,
    ⟨live.code.keep r frame,live.board.of_system sys,agrees⟩,sys,rights',frame,
    result.fixed _ (by simp),result.fixed _ (by simp),⟨?_,result.stack.trans h.stack,saved,?_⟩,?_⟩
  · rw [result.pc,h.link,suffixPC,h.ok];rfl
  · intro bad; rw [h.ok] at bad; contradiction
  · intro bytes eq
    have val := result.bytes
    rw [BlsG1Compress.RISCV64.output,h.output] at val
    exact val.trans (Option.some.inj (h.reference_eq.symm.trans eq))

end Crypto.BlsSkToPk.RISCV64
