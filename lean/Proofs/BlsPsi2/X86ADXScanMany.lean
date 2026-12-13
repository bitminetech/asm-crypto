import Proofs.BlsPsi2.X86ADXReplay
import Proofs.BlsPsi2.X86ADXScan

namespace Crypto.BlsPsi2.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsPsi2.X86Memory (lea_reg)
open Crypto.BlsG1Add.X86_64 (logicState)

def scans (s : Cpu) : Nat → Cpu
  | 0 => s
  | n+1 => execute scanPair (scans s n)

def reduce (s : Cpu) : Nat → Val
  | 0 => s.regs.get .rax
  | n+1 => reduce s n ||| s.mem.readSize .q (s.regs.get .rcx+BitVec.ofNat 64 (8*n))

structure ScanResult (s t : Cpu) (n : Nat) : Prop where
  accum : t.regs.get .rax = reduce s n
  input : t.regs.get .rcx = s.regs.get .rcx+BitVec.ofNat 64 (8*n)
  pc : t.rip = s.rip+BitVec.ofNat 64 (7*n)
  mem : t.mem = s.mem
  live : t.ms = none
  stable : ∀ r, r ≠ .rax → r ≠ .rcx → t.regs.get r = s.regs.get r

attribute [local irreducible] scans in
theorem scan_many (s : Cpu) (live : s.ms = none) (n : Nat) : ScanResult s (scans s n) n := by
  induction n with
  | zero => rw [scans]; exact ⟨rfl,(BitVec.add_zero _).symm,(BitVec.add_zero _).symm,rfl,live,fun _ _ _ => rfl⟩
  | succ n ih =>
    let t := scans s n
    have next := scan_effect t ih.live
    rw [scans]
    refine ⟨?_,?_,?_,next.memory.trans ih.mem,next.live,
      fun r a b => (next.stable r a b).trans (ih.stable r a b)⟩
    · rw [next.accum,ih.accum,ih.input,ih.mem]
      rfl
    · rw [next.input,ih.input,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [next.next,ih.pc,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]

def scanAt (index : Fin 12) := 32+7 * index.val

theorem scan_packet_checked (index : Fin 12) :
    checkPacket (scanAt index) scanPair = true := by
  rcases index with ⟨i,hi⟩
  change checkPacket (32+7 * i) scanPair = true
  interval_cases i <;> clear hi <;> decide +kernel

theorem packet_fetched_bytes {base : Val} {a : Authority} {s : Cpu} {i : Instr}
    {off : Nat} (atSite : s.rip = base+BitVec.ofNat 64 off)
    (entry : CodeAuthority x86ShaInstructions base a) (bounds : off+i.len ≤ Crypto.Keccak256.byteLength x86ShaInstructions) :
    ∀ p, DataByte (⟨false,s.rip,i.len⟩ : DataAccess) p → canonical p = true ∧ a.executable p := by
  intro p h
  rcases h with ⟨j,range,rfl⟩
  change j < i.len at range
  rw [atSite,BitVec.add_assoc,← BitVec.ofNat_add]
  exact entry.code _ (by omega)

def scanEvents (pc src : Val) : List Event :=
  [(pc,scanOr,[⟨false,src,8⟩]),(pc+3#64,scanAdvance,[])]

set_option maxRecDepth 16000 in
private theorem scan_packet_run {base : Val} {authority : Authority} {s : Cpu}
    (i : Fin 12) (pc : s.rip = base+BitVec.ofNat 64 (scanAt i))
    (code : loaded x86ShaInstructions base s) (entry : CodeAuthority x86ShaInstructions base authority)
    (live : s.ms = none)
    (reads : ∀ p, DataByte ⟨false,s.regs.get .rcx,8⟩ p → canonical p = true ∧ authority.readable p) :
    LinkedReplay (wrapper base) authority s (scanEvents s.rip (s.regs.get .rcx)) (execute scanPair s) := by
  let mid := step scanOr s
  have placed : mid.rip = s.rip+3#64 := by rw [show mid = _ from read_or s live]; rfl
  have after : mid.rip = base+BitVec.ofNat 64 (scanAt i+3) := by
    rw [placed,pc,BitVec.ofNat_add,BitVec.add_assoc]
  have active : mid.ms = none := (congrArg Cpu.ms (read_or s live)).trans live
  have fits : scanAt i+7 ≤ Crypto.Keccak256.byteLength x86ShaInstructions := by
    have h := i.isLt
    change 32+7 * i.val+7 ≤ 418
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
theorem scan_many_replay {base : Val} {authority : Authority} {s : Cpu} (pc : s.rip = base+32#64)
    (code : loaded x86ShaInstructions base s) (entry : CodeAuthority x86ShaInstructions base authority)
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

end Crypto.BlsPsi2.X86_64.ADX
