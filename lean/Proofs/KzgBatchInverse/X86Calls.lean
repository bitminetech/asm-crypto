import Proofs.KzgBatchInverse.X86Args

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse.Image
set_option maxRecDepth 25000
set_option maxHeartbeats 800000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt called call_effect)

def receiver (adx : Bool) (base : Address) (c : Site) := base + BitVec.ofInt 64 (delta adx c)
def link (base : Address) (c : Site) := base + BitVec.ofNat 64 (site c + 5)

theorem position (c : Site) : startPC c + argSize c = site c := by cases c <;> rfl

def entered (adx : Bool) (base : Val) (c : Site) (s : Cpu) :=
  called base (site c) (delta adx c) (prepared c s)

theorem invoke (adx : Bool) (base : Val) (c : Site) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (startPC c)) (live : s.ms = none)
    (ok : canonical (receiver adx base c) = true) :
    execute (arguments c ++ callCode adx c) s = entered adx base c s := by
  rw [Crypto.Poly1305.X86_64.execute_append,prepare_effect _ _ live,call_bytes]
  refine call_effect base (site c) (delta adx c) (prepared c s) ?_ live ok
  change s.rip + BitVec.ofNat 64 (argSize c) = _
  rw [pc,BitVec.add_assoc,← BitVec.ofNat_add,position]

structure Entered (adx : Bool) (base : Address) (c : Site) (s t : Cpu) : Prop where
  pc : t.rip = receiver adx base c
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  first : t.regs.get .rdi = c.first (s.regs.get .rsp) (s.regs.get .r15)
  second : t.regs.get .rsi = c.second (s.regs.get .rsp) (s.regs.get .r14)
  third : t.regs.get .rdx = c.third (s.regs.get .rsp) (s.regs.get .rdx)
  dest : t.regs.get .rbx = s.regs.get .rbx
  source : t.regs.get .rbp = s.regs.get .rbp
  count : t.regs.get .r12 = s.regs.get .r12
  index : t.regs.get .r13 = s.regs.get .r13
  input : t.regs.get .r14 = s.regs.get .r14
  output : t.regs.get .r15 = s.regs.get .r15
  mem : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (link base c)
  live : t.ms = s.ms

theorem entered_effect (adx : Bool) (base : Address) (c : Site) (s : Cpu) :
    Entered adx base c s (entered adx base c s) := by
  cases c <;> constructor <;>
    simp (config := {decide := true}) [entered,receiver,link,site,delta,prepared,
      Site.first,Site.second,Site.third,argSize,called]

end Crypto.Kzg.BatchInverse.X86_64
