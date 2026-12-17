import Proofs.BlsG2Uncompress.X86Layout
import Proofs.BlsG2Uncompress.Zero
import Proofs.BlsFp12CyclotomicPow.X86Zero

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000
namespace Crypto.BlsG2Uncompress.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp12CyclotomicPow.X86_64 (zeroWord zero_prefix)
open Crypto.HMACSHA256.ARM64 (writeWords)

def zeroIndex : ZeroSite → Nat
  | .infinityX => 48
  | .infinityYZ => 76
  | .finiteZ => 209

def zeroLength : ZeroSite → Nat
  | .infinityX => 4
  | .infinityYZ => 7
  | .finiteZ => 8

def zeroBase : ZeroSite → GPR
  | .infinityX | .infinityYZ => .rbp
  | .finiteZ => .rsp

def zeroStart (site : ZeroSite) : List Instr :=
  [⟨.lea .q .rcx {base := some (zeroBase site), disp := BitVec.ofNat 64 site.offset}, zeroLength site⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩]

def zeroCode (site : ZeroSite) := zeroStart site ++ (List.replicate site.words zeroWord).flatten

theorem zero_code (adx : Bool) (site : ZeroSite) :
    ((code adx).drop (zeroIndex site)).take (2 + 2 * site.words) = zeroCode site := by
  cases adx <;> cases site <;> decide +kernel

theorem zero_start (site : ZeroSite) (s : Cpu) (live : s.ms = none) :
    let out := execute (zeroStart site) s
    out.regs.get .rcx = site.dest (s.regs.get .rbp) (s.regs.get .rsp) ∧ out.regs.get .rax = 0#64 ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + BitVec.ofNat 64 (zeroLength site + 2) := by
  let mid := { s with
    regs := s.regs.set .rcx (s.regs.get (zeroBase site) + BitVec.ofNat 64 site.offset)
    rip := s.rip + BitVec.ofNat 64 (zeroLength site)}
  have prepare : step ⟨.lea .q .rcx {base := some (zeroBase site), disp := BitVec.ofNat 64 site.offset}, zeroLength site⟩ s = mid :=
    Crypto.BlsFp2Neg.X86_64.lea_reg s .rcx (zeroBase site) _ (zeroLength site) live
  have ready : mid.ms = none := live
  simp only [zeroStart, execute, List.foldl_cons, List.foldl_nil, prepare,
    Crypto.HMACSHA256.X86_64.xor_accumulator _ ready]
  cases site <;> simp (config := {decide := true}) [Cpu.undefBit, mid, Regs.get_set_ne,
    BitVec.add_assoc, live, zeroLength, zeroBase, ZeroSite.dest]

theorem zero_output (site : ZeroSite) (s : Cpu) (live : s.ms = none) :
    byteView (execute (zeroCode site) s).mem =
      writeWords (byteView s.mem) (site.dest (s.regs.get .rbp) (s.regs.get .rsp)) (fun _ => 0#64)
        site.words := by
  let mid := execute (zeroStart site) s
  have ready := zero_start site s live
  have facts := zero_prefix mid ready.2.2.2.1 ready.2.1 site.words
  rw [zeroCode, execute_append]
  change byteView (execute (List.replicate site.words zeroWord).flatten mid).mem = _
  rw [facts.1, ready.1, ready.2.2.1]

#print axioms zero_code
#print axioms zero_start
#print axioms zero_output

end Crypto.BlsG2Uncompress.X86_64
