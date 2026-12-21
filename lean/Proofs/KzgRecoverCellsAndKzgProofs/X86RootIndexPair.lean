import Proofs.KzgRecoverCellsAndKzgProofs.X86RootIndexRun

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.RootIndex
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed)
open Transform (Log)
open Crypto.Kzg.TrustedSetupOfBytes.X86_64.Wrapper

structure Ready (c : Context) (i : Nat) (s : Cpu) : Prop where
  pc : s.rip = c.base + 513#64
  image : Installed c s
  src : s.regs.get .rax = BitVec.ofNat 64 i
  live : s.ms = none
  count : s.regs.get .rcx = 7#64
  acc : s.regs.get .rsi = 0
  target : canonical (c.base + 513#64) = true

structure Run (c : Context) (i : Nat) (s : Cpu) (xs : Log) (t : Cpu) : Prop where
  path : Crypto.X86_64.Linked.LinkedReplay (family c.adx c.base) c.auth s xs t
  pc : t.rip = c.base + 533#64
  stable : Stable s t
  value : t.regs.get .rsi = BitVec.ofNat 64 (Short.reverse i)

variable {c : Context} {s t : Cpu} {i : Nat}

def trace (c : Context) := revLog (c.base + 424#64) 7

theorem Ready.run (h : Ready c i s) (lt : i < 128) :
    ∃ t, Run c i s (trace c) t := by
  obtain ⟨t,path,pc,stable,value⟩ := rev_run (c := c) 6 (by decide) s h.live h.pc h.count h.target h.image
  refine ⟨t,path,pc,stable,?_⟩
  rw [value,h.src,h.acc]
  exact Short.loop lt

theorem Ready.paired (h : Ready c i s) (k : Ready c i t) (lt : i < 128) :
    ∃ xs : Log, ∃ y z, Run c i s xs y ∧ Run c i t xs z ∧ xs.length = 49 := by
  obtain ⟨y,a⟩ := h.run lt
  obtain ⟨z,b⟩ := k.run lt
  exact ⟨_,y,z,a,b,rev_length _ 7⟩

#print axioms Ready.run
#print axioms Ready.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.RootIndex
