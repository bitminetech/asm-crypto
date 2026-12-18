import Proofs.BlsXmd.X86AcceleratedHash
import Proofs.BlsXmd.X86Access

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsXmd.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte platformState)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses copyByte rangeEvents)
open Crypto.Keccak256 (byteLength)

open Crypto.X86_64 (NativeSerial SameContext byteView ReportedAccess ScheduledExecution)
open Crypto.X86_64.SHA (stablePlatform)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (authorized_event ScopedAuthority)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.BlsXmd (packet)

def Image.accelerated : Image → Bool
  | .linuxShaProbe | .linuxShaRunner | .windowsShaProbe | .windowsShaRunner | .macosShaProbe => true
  | _ => false

def hashBytes (image : Image) : Array UInt8 :=
  if image.accelerated then Crypto.X86_64.SHA.image else Crypto.X86_64.image


structure Context where
  image : Image
  base : Val
  sc : BorrowScope
  auth : Authority
  grants : ScopedAuthority sc auth
  canonicalData : ∀ p, sc.protected p → canonical p = true
  readable : ∀ p, sc.protected p → auth.readable p
  writable : ∀ p, sc.exclusive p → auth.writable p
  readonly : ∀ p, auth.executable p → ¬auth.writable p

def Context.sha (c : Context) := c.base + BitVec.ofInt 64 c.image.artifact.shaDelta
def Context.hashRegion (c : Context) : Region := ⟨c.sha,(hashBytes c.image).size⟩
def Context.hashLoaded (c : Context) (s : Cpu) : Prop :=
  ∀ i, i < (hashBytes c.image).size →
    s.mem.read (c.sha + BitVec.ofNat 64 i) = (hashBytes c.image)[i]!.toBitVec

def recordSHA (e : Crypto.X86_64.SHA.Event) : Event :=
  (e.observation.pc, e.instruction, e.observation.accesses)

theorem stable_of_platform {a b : Cpu} (h : platformState a = platformState b) :
    stablePlatform a = stablePlatform b :=
  congrArg (fun p => (p.1, p.2.1, p.2.2.2)) h


variable {c d : Context} {s t u v : Cpu} {ev trace : List Event} {a b : ByteArray}

inductive HashRun (c : Context) (a : ByteArray) (s t : Cpu) : List Event → Prop where
  | scalar {log : List Event} (slow : c.image.accelerated = false)
      (ran : NativeSerial c.sha s t (packet a) (packet a).size c.auth log) :
      HashRun c a s t log
  | sha {log : List Crypto.X86_64.SHA.Event} (fast : c.image.accelerated = true)
      (ran : Accelerated.Hash c.sha s t a c.auth log)
      (holds : ∀ p, Crypto.X86_64.SHA.protectedBytes c.sha s (packet a).size p → c.sc.protected p)
      (stores : ∀ p, (Crypto.X86_64.SHA.borrowScope c.sha s (packet a).size).exclusive p →
        c.sc.exclusive p) :
      HashRun c a s t (log.map recordSHA)

theorem HashRun.public (left : HashRun c a s t ev) (right : HashRun d b u v trace)
    (speed : c.image = d.image) (addr : c.sha = d.sha)
    (same : SameContext s u (packet a) (packet b)) : ev = trace := by
  cases left with
  | scalar slow first =>
    cases right with
    | scalar _ second =>
      rw [first.publicTrace,second.publicTrace,addr]
      exact Crypto.X86_64.same_call_events same
    | sha fast => rw [speed,fast] at slow; contradiction
  | sha fast first =>
    cases right with
    | scalar slow => rw [speed,slow] at fast; contradiction
    | sha _ second =>
      rw [addr] at first
      exact congrArg (List.map recordSHA)
        (Accelerated.same_trace first second same.count same.stack same.input same.output same.link)

theorem HashRun.platform (run : HashRun c a s t ev) : stablePlatform t = stablePlatform s := by
  cases run with
  | scalar _ ran => exact stable_of_platform ran.platform
  | sha _ ran => exact ran.platform

structure HashReturn (s t : Cpu) : Prop where
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8
  saved : ∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)
  live : t.ms = none
  frame : ∀ p, ¬(Crypto.X86_64.outputRegion s).Contains p → ¬(Crypto.X86_64.stackRegion s).Contains p →
    t.mem.read p = s.mem.read p

theorem HashRun.result (run : HashRun c a s t ev) (avail : 504 ≤ (s.regs.get .rsp).toNat) :
    HashReturn s t := by
  cases run with
  | scalar _ ran => exact ⟨ran.result.pc, ran.result.stack, ran.result.saved, ran.result.live, ran.result.frame⟩
  | sha _ ran =>
    refine ⟨ran.result.pc, ran.result.stack, fun i => ran.result.saved _ ?_, ?_, ?_⟩
    · exact (show ∀ i : Fin 6, Crypto.X86_64.SHA.ShouldPreserve (Crypto.X86_64.savedReg i) by
        unfold Crypto.X86_64.SHA.ShouldPreserve
        decide +kernel) i
    · have alive := ran.result.live
      cases h : t.ms with
      | none => rfl
      | some => simp [Cpu.stopped, h] at alive
    · intro p data stack
      apply ran.result.frame
      · have outside : ¬(Crypto.X86_64.SHA.callMemory c.sha s (packet a).size).frame.Contains p := by
          intro hit
          apply stack
          have available := ran.entry.stackAvailable
          change (s.regs.get .rsp - 136#64).toNat ≤ p.toNat ∧ p.toNat < (s.regs.get .rsp - 136#64).toNat + 136 at hit
          change (s.regs.get .rsp - 504#64).toNat ≤ p.toNat ∧ p.toNat < (s.regs.get .rsp - 504#64).toNat + 512
          have first := Crypto.HMACSHA256.frame_base_end (s.regs.get .rsp) 136 available
          have second := Crypto.HMACSHA256.frame_base_end (s.regs.get .rsp) 504 avail
          change (s.regs.get .rsp - 136#64).toNat + 136 = _ at first
          change (s.regs.get .rsp - 504#64).toNat + 504 = _ at second
          omega
        exact Nat.le_trans (show 128 ≤ 136 by decide)
          (caller_outside_delta _ ran.entry.memory.frameValid p outside)
      · intro j hj eq
        exact data (eq.symm ▸ caller_region_contains_offset _ ran.entry.memory.digestValid j hj)

#print axioms stable_of_platform
#print axioms HashRun.public
#print axioms HashRun.platform
#print axioms HashRun.result

end Crypto.BlsXmd.X86_64
