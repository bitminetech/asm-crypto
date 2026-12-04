import Proofs.BlsFp6MulV.X86Entry
import Proofs.BlsFp6MulV.X86Copy
import Proofs.BlsFp6MulV.Memory

namespace Crypto.BlsFp6MulV.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
open Crypto.BlsG1Neg.X86_64 (copyEventsSeries copy_sequence_events observations)

inductive Phase where
  | high | middle | low

def Phase.setup : Phase → List Instr
  | .high => highArgs
  | .middle => middleArgs
  | .low => lowArgs

def Phase.sourceReg : Phase → GPR
  | .low => .rsp
  | _ => .rbp

def Phase.sourceOffset : Phase → Val
  | .high => 96
  | _ => 0

def Phase.targetOffset : Phase → Val
  | .high => 192
  | .middle => 96
  | .low => 0

def Phase.bytes : Phase → Nat
  | .high => 11
  | .middle => 8
  | .low => 7

def Phase.source (kind : Phase) (s : Cpu) := s.regs.get kind.sourceReg + kind.sourceOffset
def Phase.target (kind : Phase) (s : Cpu) := s.regs.get .rbx + kind.targetOffset

def Phase.run (kind : Phase) (s : Cpu) := execute (kind.setup ++ copy) s

structure Phase.Routed (kind : Phase) (s t : Cpu) : Prop where
  source : src t = kind.source s
  target : dst t = kind.target s
  savedDst : t.regs.get .rbx = s.regs.get .rbx
  savedSrc : t.regs.get .rbp = s.regs.get .rbp
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  live : t.ms = none
  cursor : t.rip = s.rip + BitVec.ofNat 64 kind.bytes

theorem setup_effect (kind : Phase) (s : Cpu) (live : s.ms = none) :
    kind.Routed s (execute kind.setup s) := by
  cases kind with
  | high =>
    simp only [Phase.setup, highArgs, execute, List.foldl_cons, List.foldl_nil]
    rw [lea_reg _ .rcx .rbp 96 4 live, lea_reg _ .rdx .rbx 192 7 (by exact live)]
    constructor <;> simp (config := {decide := true}) [src, dst, Phase.source, Phase.target, Phase.sourceReg,
      Phase.sourceOffset, Phase.targetOffset, Phase.bytes, Regs.get_set_ne, live, BitVec.add_assoc]
  | middle =>
    simp only [Phase.setup, middleArgs, execute, List.foldl_cons, List.foldl_nil]
    rw [lea_reg _ .rcx .rbp 0 4 live, lea_reg _ .rdx .rbx 96 4 (by exact live)]
    constructor <;> simp (config := {decide := true}) [src, dst, Phase.source, Phase.target, Phase.sourceReg,
      Phase.sourceOffset, Phase.targetOffset, Phase.bytes, Regs.get_set_ne, live, BitVec.add_assoc]
  | low =>
    simp only [Phase.setup, lowArgs, execute, List.foldl_cons, List.foldl_nil]
    rw [lea_reg _ .rcx .rsp 0 4 live, lea_reg _ .rdx .rbx 0 3 (by exact live)]
    constructor <;> simp (config := {decide := true}) [src, dst, Phase.source, Phase.target, Phase.sourceReg,
      Phase.sourceOffset, Phase.targetOffset, Phase.bytes, Regs.get_set_ne, live, BitVec.add_assoc]

structure Phase.Effect (kind : Phase) (s t : Cpu) : Prop where
  memory : byteView t.mem = copyWords (byteView s.mem) (kind.target s) (kind.source s) 12
  savedDst : t.regs.get .rbx = s.regs.get .rbx
  savedSrc : t.regs.get .rbp = s.regs.get .rbp
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  pc : t.rip = s.rip + BitVec.ofNat 64 (kind.bytes + 168)

theorem phase_effect (kind : Phase) (s : Cpu) (live : s.ms = none)
    (target : (copiedRegion (kind.target s) 12).Valid) (source : (copiedRegion (kind.source s) 12).Valid)
    (apart : (copiedRegion (kind.target s) 12).Disjoint (copiedRegion (kind.source s) 12)) :
    kind.Effect s (kind.run s) := by
  let pre := execute kind.setup s
  have setup : kind.Routed s pre := setup_effect kind s live
  have run := copy_prefix pre setup.live (by rw [setup.target]; exact target)
    (by rw [setup.source]; exact source) (.inr (by rw [setup.target, setup.source]; exact apart)) 12 (by decide)
  unfold Phase.run
  rw [execute_append]
  refine ⟨?_, run.dstSaved.trans setup.savedDst, run.srcSaved.trans setup.savedSrc, run.stack.trans setup.stack, run.live, ?_⟩
  · rw [copy, run.memory, setup.memory, setup.target, setup.source]
  · rw [copy, run.pc, setup.cursor, BitVec.add_assoc, BitVec.ofNat_add]

theorem phase_copy_events (kind : Phase) (s : Cpu) (live : s.ms = none) :
    observations copy (execute kind.setup s) =
      copyEventsSeries (s.rip + BitVec.ofNat 64 kind.bytes) (kind.source s) (kind.target s) 12 := by
  let pre := execute kind.setup s
  have step := setup_effect kind s live
  have seen : observations copy pre = copyEventsSeries pre.rip (src pre) (dst pre) 12 :=
    copy_sequence_events 12 pre step.live
  rw [seen, step.cursor, step.source, step.target]

end Crypto.BlsFp6MulV.X86_64
