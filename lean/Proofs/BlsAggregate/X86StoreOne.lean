import Proofs.BlsG1Uncompress.ARMBytes
import Proofs.BlsG2Uncompress.X86OutputCopy
import Proofs.BlsFp12CyclotomicPow.X86Seed

import Proofs.BlsAggregate.X86Capture
import Proofs.BlsAggregate.X86Fragments

namespace Crypto.BlsAggregate.X86_64

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

open Crypto.BlsAggregate.Image
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect execute_append)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord copy_six_prefix)

inductive OneSite where
  | infinityX | infinityY

def OneSite.offset : OneSite → Nat
  | .infinityX => 43
  | .infinityY => 149

def OneSite.index : OneSite → Nat
  | .infinityX => 14
  | .infinityY => 42

def OneSite.destination : OneSite → Cpu → Val
  | .infinityX => fun s => s.regs.get .rsp
  | .infinityY => fun s => s.regs.get .rsp + 96#64

def OneSite.target : OneSite → Instr
  | .infinityX => leaWord .rdx .rsp 0 4
  | .infinityY => leaWord .rdx .rsp 96 5

def OneSite.setup (site : OneSite) : List Instr :=
  [⟨.lea .q .rcx {ripRel := true, disp := BitVec.ofInt 64 (x86OneDelta - site.offset - 7)}, 7⟩,
    site.target]
def OneSite.code (site : OneSite) : List Instr := site.setup ++ ((List.range 6).map copyOneWord).flatten

theorem one_code (site : OneSite) : span site.index 14 = site.code := by
  cases site <;> decide +kernel

structure OneReady (site : OneSite) (base : Val) (s t : Cpu) : Prop where
  source : src t = base + BitVec.ofNat 64 x86OneDelta.toNat
  dest : dst t = site.destination s
  memory : t.mem = s.mem
  live : t.ms = none

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem setup_one (site : OneSite) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) : OneReady site base s (execute site.setup s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [OneSite.setup, OneSite.target, OneSite.offset, OneSite.destination,
      execute, leaWord, Crypto.ChaCha20.X86_64.fromReg, src, dst, X86.step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset,
      Cpu.getReg, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, pc, x86OneDelta]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem store_one (site : OneSite) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (sourceValid : (copiedRegion (base + BitVec.ofNat 64 x86OneDelta.toNat) 6).Valid)
    (destValid : (copiedRegion (site.destination s) 6).Valid)
    (separate : (copiedRegion (site.destination s) 6).Disjoint
      (copiedRegion (base + BitVec.ofNat 64 x86OneDelta.toNat) 6)) :
    byteView (execute site.code s).mem =
      copyWords (byteView s.mem) (site.destination s) (base + BitVec.ofNat 64 x86OneDelta.toNat) 6 := by
  let mid := execute site.setup s
  have ready := setup_one site base s live pc
  have dest : dst mid = site.destination s := ready.dest
  have source : src mid = base + BitVec.ofNat 64 x86OneDelta.toNat := ready.source
  have facts := copy_six_prefix mid ready.live (by rw [dest]; exact destValid)
    (by rw [source]; exact sourceValid) (by rw [dest, source]; exact separate) 6 (by decide)
  rw [OneSite.code, execute_append]
  change byteView (execute ((List.range 6).map copyOneWord).flatten mid).mem = _
  rw [facts.1, source, dest, ready.memory]

#print axioms one_code
#print axioms setup_one
#print axioms store_one

end Crypto.BlsAggregate.X86_64
