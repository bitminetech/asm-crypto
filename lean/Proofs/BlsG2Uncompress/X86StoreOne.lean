import Proofs.BlsG1Uncompress.ARMBytes
import Proofs.BlsG2Uncompress.X86OutputCopy
import Proofs.BlsFp12CyclotomicPow.X86Seed

namespace Crypto.BlsG2Uncompress.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect execute_append)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord copy_six_prefix)

inductive OneSite where
  | infinityX | infinityY | finiteZ

def OneSite.offset : OneSite → Nat
  | .infinityX => 0x88
  | .infinityY => 0xf1
  | .finiteZ => 0x319

def OneSite.index : OneSite → Nat
  | .infinityX => 34
  | .infinityY => 62
  | .finiteZ => 195

def OneSite.destination : OneSite → Cpu → Val
  | .infinityX => fun s => s.regs.get .rbp
  | .infinityY => fun s => s.regs.get .rbp + 96#64
  | .finiteZ => fun s => s.regs.get .rsp + 192#64

def OneSite.target : OneSite → Instr
  | .infinityX => leaWord .rdx .rbp 0 4
  | .infinityY => leaWord .rdx .rbp 96 4
  | .finiteZ => leaWord .rdx .rsp 192 8

def OneSite.setup (site : OneSite) : List Instr :=
  [⟨.lea .q .rcx {ripRel := true, disp := BitVec.ofInt 64 (x86OneDelta - site.offset - 7)}, 7⟩,
    site.target]
def OneSite.code (site : OneSite) : List Instr := site.setup ++ ((List.range 6).map copyOneWord).flatten

theorem one_code (adx : Bool) (site : OneSite) : ((code adx).drop site.index).take 14 = site.code := by
  cases adx <;> cases site <;> decide +kernel

structure OneReady (site : OneSite) (base : Val) (s t : Cpu) : Prop where
  source : src t = base + BitVec.ofNat 64 x86OneDelta
  dest : dst t = site.destination s
  memory : t.mem = s.mem
  live : t.ms = none

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem setup_one (site : OneSite) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) : OneReady site base s (execute site.setup s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [OneSite.setup, OneSite.target, OneSite.offset, OneSite.destination,
      execute, leaWord, Crypto.ChaCha20.X86_64.fromReg, src, dst, step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset,
      Cpu.getReg, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, pc, x86OneDelta]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem store_one (site : OneSite) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (sourceValid : (copiedRegion (base + BitVec.ofNat 64 x86OneDelta) 6).Valid)
    (destValid : (copiedRegion (site.destination s) 6).Valid)
    (separate : (copiedRegion (site.destination s) 6).Disjoint
      (copiedRegion (base + BitVec.ofNat 64 x86OneDelta) 6)) :
    byteView (execute site.code s).mem =
      copyWords (byteView s.mem) (site.destination s) (base + BitVec.ofNat 64 x86OneDelta) 6 := by
  let mid := execute site.setup s
  have ready := setup_one site base s live pc
  have dest : dst mid = site.destination s := ready.dest
  have source : src mid = base + BitVec.ofNat 64 x86OneDelta := ready.source
  have facts := copy_six_prefix mid ready.live (by rw [dest]; exact destValid)
    (by rw [source]; exact sourceValid) (by rw [dest, source]; exact separate) 6 (by decide)
  rw [OneSite.code, execute_append]
  change byteView (execute ((List.range 6).map copyOneWord).flatten mid).mem = _
  rw [facts.1, source, dest, ready.memory]

theorem stored_one_bytes (site : OneSite) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (sourceValid : (copiedRegion (base + BitVec.ofNat 64 x86OneDelta) 6).Valid)
    (destValid : (copiedRegion (site.destination s) 6).Valid)
    (separate : (copiedRegion (site.destination s) 6).Disjoint
      (copiedRegion (base + BitVec.ofNat 64 x86OneDelta) 6)) :
    (Crypto.BlsFpNeg.ARM64.readWords (byteView (execute site.code s).mem) (site.destination s)).bytes =
      (Crypto.BlsFpNeg.ARM64.readWords (byteView s.mem) (base + BitVec.ofNat 64 x86OneDelta)).bytes := by
  rw [store_one site base s live pc sourceValid destValid separate]
  exact congrArg Crypto.BlsFpNeg.Words.bytes (Crypto.BlsG1Uncompress.ARM64.copied_field _ _ _)

theorem stored_one_outside (site : OneSite) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (sourceValid : (copiedRegion (base + BitVec.ofNat 64 x86OneDelta) 6).Valid)
    (destValid : (copiedRegion (site.destination s) 6).Valid)
    (separate : (copiedRegion (site.destination s) 6).Disjoint
      (copiedRegion (base + BitVec.ofNat 64 x86OneDelta) 6))
    (p : Val) (outside : ¬(copiedRegion (site.destination s) 6).Contains p) :
    (byteView (execute site.code s).mem).cells p = (byteView s.mem).cells p := by
  rw [store_one site base s live pc sourceValid destValid separate]
  exact Crypto.BlsFp12Conjugate.copied_outside _ _ _ _ destValid p outside

#print axioms one_code
#print axioms setup_one
#print axioms store_one
#print axioms stored_one_bytes
#print axioms stored_one_outside

end Crypto.BlsG2Uncompress.X86_64
