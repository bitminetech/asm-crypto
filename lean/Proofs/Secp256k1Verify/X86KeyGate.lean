import Proofs.Secp256k1Verify.X86Decoded

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)

def keyGate : List Instr := [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,⟨.jcc .ne 1058#64,6⟩]

structure Branch (s t : Cpu) : Prop where
  pc : t.rip = s.rip + if s.regs.get .rax = 0#64 then 9#64 else 1067#64
  regs : t.regs = s.regs
  mem : t.mem = s.mem
  live : t.ms = none

def peerTested (s : Cpu) : Cpu :=
  {s with flags := Flags.logic .q (s.regs.get .rax) s.oracle.draw.1 s.flags
          oracle := s.oracle.draw.2
          rip := s.rip + 3#64}

theorem peer_test (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ s = peerTested s := by
  simp [peerTested, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,Value.trunc]
  congr 1
  bv_kernel

theorem branch (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 1067#64) = true) :
    Branch s (runOps keyGate s) := by
  have pc : (peerTested s).rip + 6#64 + 1058#64 = s.rip + 1067#64 := by
    simp only [peerTested,BitVec.add_assoc]; rfl
  simp only [keyGate,runOps,List.foldl_cons,List.foldl_nil,peer_test _ live]
  rw [step_jcc _ _ (show (peerTested s).ms = none from live) (by intro _; rwa [pc])]
  have condition : Cc.ne.eval (peerTested s).flags = !(s.regs.get .rax == 0#64) := by
    simp [peerTested,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask]
    bv_kernel
  rw [condition]
  refine ⟨?_,rfl,rfl,live⟩
  change (if !(s.regs.get .rax == 0#64) then (peerTested s).rip + 6#64 + 1058#64
    else (peerTested s).rip + 6#64) = _
  rw [pc]
  by_cases h : s.regs.get .rax = 0#64 <;> simp [h,peerTested,BitVec.add_assoc]

def tested (s : Cpu) := runOps keyGate s

theorem keyGate_bytes : span 15 2 = keyGate := by decide +kernel

theorem keyGate_checked :
    checkFragment 48 keyGate = true := by
  decide +kernel

structure KeyStart (base : BitVec 64) (a : Authority) (u : Cpu) : Prop where
  pc : u.rip = base + 48#64
  live : u.ms = none
  image : BoundCode base a u
  target : canonical (base + 1115#64) = true

variable {base a s t}

theorem KeyStart.effect (h : KeyStart base a s) : Branch s (tested s) :=
  branch s h.live (by rw [h.pc,BitVec.add_assoc]; exact h.target)

theorem KeyStart.replay (h : KeyStart base a s) :
    LinkedReplay (family base) a s (parentTrace keyGate s) (tested s) := by
  refine fragment_replay keyGate_checked h.pc h.image.loaded h.image.rights ?_ h.effect.live
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem KeyStart.public {b} (h : KeyStart base a s) (g : KeyStart base b t) :
    parentTrace keyGate s = parentTrace keyGate t := by
  simp only [keyGate,parentTrace,peer_test _ h.live,peer_test _ g.live]
  simp [peerTested,h.pc,g.pc,observes,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess]

end Crypto.Secp256k1.Verify.X86_64
