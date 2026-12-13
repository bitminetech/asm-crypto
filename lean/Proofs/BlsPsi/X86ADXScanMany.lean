import Proofs.BlsPsi.X86ADXMask
import Proofs.BlsPsi.X86ADXDispatch
import Proofs.BlsPsi2.X86ScanMany

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.BlsPsi2.X86_64 (scanOr scanAdvance scanPair scan_effect read_or scans scan_many ScanResult)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsG1Add.X86_64 (logicState)

def scanAt (index : Fin 12) := 35+7 * index.val

theorem scan_packet_checked (index : Fin 12) :
    checkPacket (scanAt index) scanPair = true := by
  rcases index with ⟨i,hi⟩
  change checkPacket (35+7 * i) scanPair = true
  interval_cases i <;> clear hi <;> decide +kernel

def scanEvents (pc src : Val) : List Event :=
  [(pc,scanOr,[⟨false,src,8⟩]),(pc+3#64,scanAdvance,[])]

set_option maxRecDepth 16000 in
private theorem scan_packet_run {base : Val} {authority : Authority} {s : Cpu}
    (i : Fin 12) (pc : s.rip = base+BitVec.ofNat 64 (scanAt i))
    (code : loaded x86ADXInstructions base s) (entry : CodeAuthority x86ADXInstructions base authority)
    (live : s.ms = none)
    (reads : ∀ p, DataByte ⟨false,s.regs.get .rcx,8⟩ p → canonical p = true ∧ authority.readable p) :
    LinkedReplay (wrapper base) authority s (scanEvents s.rip (s.regs.get .rcx)) (execute scanPair s) := by
  let mid := step scanOr s
  have placed : mid.rip = s.rip+3#64 := by rw [show mid = _ from read_or s live]; rfl
  have after : mid.rip = base+BitVec.ofNat 64 (scanAt i+3) := by
    rw [placed,pc,BitVec.ofNat_add,BitVec.add_assoc]
  have active : mid.ms = none := (congrArg Cpu.ms (read_or s live)).trans live
  have fits : scanAt i+7 ≤ Crypto.Keccak256.byteLength x86ADXInstructions := by
    have h := i.isLt
    change 35+7 * i.val+7 ≤ 606
    omega
  have a : observes s scanOr = some [⟨false,s.regs.get .rcx,8⟩] := by
    simp [observes,scanOr,setFinite,negateMask,Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset]
  have b : observes mid scanAdvance = some [] := rfl
  refine replay_packet (scan_packet_checked i) code entry ?_
  refine ⟨_,_,pc,live,a,⟨packet_fetched_bytes pc entry (by change scanAt i+3 ≤ _; omega),?_⟩,rfl,?_⟩
  · intro address member p hit
    rcases List.mem_singleton.mp member with rfl
    exact reads p hit
  · refine ⟨[],[],after,active,b,⟨packet_fetched_bytes after entry (by change scanAt i+3+4 ≤ _; omega),
      by simp⟩,?_,rfl,rfl⟩
    rw [placed]

def scanSchedule (pc src : Val) : Nat → List Event
  | 0 => []
  | n+1 => scanSchedule pc src n ++ scanEvents (pc+BitVec.ofNat 64 (7*n)) (src+BitVec.ofNat 64 (8*n))

attribute [local irreducible] scans in
theorem scan_many_replay {base : Val} {authority : Authority} {s : Cpu} (pc : s.rip = base+35#64)
    (code : loaded x86ADXInstructions base s) (entry : CodeAuthority x86ADXInstructions base authority)
    (live : s.ms = none)
    (read : ∀ (i : Fin 12) p, DataByte ⟨false,s.regs.get .rcx+BitVec.ofNat 64 (8 * i.val),8⟩ p →
      canonical p = true ∧ authority.readable p)
    (n : Nat) (fits : n ≤ 12) :
    LinkedReplay (wrapper base) authority s (scanSchedule s.rip (s.regs.get .rcx) n) (scans s n) := by
  induction n with
  | zero => rw [scans]; exact .nil _
  | succ n ih =>
    let mid := scans s n
    let idx : Fin 12 := ⟨n,by omega⟩
    have early := ih (by omega)
    have facts := scan_many s live n
    have place : mid.rip = base+BitVec.ofNat 64 (scanAt idx) := by
      rw [show mid.rip = _ from facts.pc,pc,scanAt,BitVec.ofNat_add,BitVec.add_assoc]
    have grants (p : Val) (h : DataByte ⟨false,mid.regs.get .rcx,8⟩ p) : canonical p = true ∧ authority.readable p := by
      rw [facts.input] at h
      exact read idx p h
    have late := scan_packet_run idx place (early.keeps_code entry code) entry facts.live grants
    rw [facts.pc,facts.input] at late
    rw [scans]
    exact early.append late

end Crypto.BlsPsi.X86_64.ADX
