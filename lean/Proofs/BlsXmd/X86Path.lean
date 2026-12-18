import Proofs.BlsXmd.X86Hash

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

variable {c d : Context} {s t u v : Cpu} {ev trace : List Event} {a b : ByteArray}

variable {off : Nat} {ops : List Instr} {j : Bool}

def part (c : Context) (outer : Bool) : Section := if outer then .wrapper else .worker c.image
def start (c : Context) (outer : Bool) : Val := if outer then c.base + 6336#64 else c.base

structure Placed (c : Context) (outer : Bool) (s : Cpu) : Prop where
  text : CodeAuthority (chunks (part c outer)) (start c outer) c.auth
  code : loaded (chunks (part c outer)) (start c outer) s

abbrev Local (c : Context) (outer : Bool) := LinkedReplay (family (part c outer) (start c outer)) c.auth

inductive Path (c : Context) : Cpu → List Event → Cpu → Prop where
  | scalar {j s t log} (entry : Placed c j s) (run : Local c j s log t) : Path c s log t
  | hash {s t log a} (run : HashRun c a s t log)
      (space : 504 ≤ (s.regs.get .rsp).toNat)
      (held : ∀ p, (Crypto.X86_64.outputRegion s).Contains p ∨
        (Crypto.X86_64.stackRegion s).Contains p → c.sc.exclusive p) : Path c s log t
  | append {s t u head tail} (first : Path c s head t) (last : Path c t tail u) :
      Path c s (head ++ tail) u

theorem Path.frame (path : Path c s ev t) (p : Val) (away : ¬c.sc.exclusive p) :
    t.mem.read p = s.mem.read p := by
  induction path with
  | scalar _ run => exact run.keeps_unwritable _ (fun h => away (c.grants.write _ h))
  | hash run space held =>
    exact (run.result space).frame p (fun h => away (held _ (.inl h))) (fun h => away (held _ (.inr h)))
  | append _ _ l r => exact r.trans l

theorem Path.platform (path : Path c s ev t) : stablePlatform t = stablePlatform s := by
  induction path with
  | scalar _ run => exact stable_of_platform run.keeps_platform
  | hash run => exact run.platform
  | append _ _ l r => exact r.trans l

theorem Path.df (path : Path c s ev t) : t.flags.df = s.flags.df :=
  congrArg (fun p => p.2.2.2.2) path.platform

theorem Placed.keep (h : Placed c j s) (path : Path c s ev t) : Placed c j t := by
  refine ⟨h.text,?_⟩
  intro i hi
  have safe := c.readonly _ (h.text.code i hi).2
  exact (congrArg UInt8.ofBitVec (path.frame _ (fun x => safe (c.writable _ x)))).trans (h.code i hi)

theorem Placed.run (h : Placed c j s)
    (check : checkSequence (part c j) off ops = true)
    (pc : s.rip = start c j + BitVec.ofNat 64 off)
    (finish : (X86.run ops s).ms = none)
    (perm : ∀ d ∈ accesses ops s, Granted c.auth d) :
    Path c s (rangeEvents ops s) (X86.run ops s) :=
  .scalar h (replay check pc h.text h.code finish perm)

structure Loaded (c : Context) (s : Cpu) : Prop where
  worker : Placed c false s
  sha : c.hashLoaded s
  exec : ∀ i < (hashBytes c.image).size, c.auth.executable (c.sha + BitVec.ofNat 64 i)

theorem Loaded.keep (h : Loaded c s) (path : Path c s ev t) : Loaded c t := by
  refine ⟨h.worker.keep path,?_,h.exec⟩
  intro i hi
  have safe := c.readonly _ (h.exec i hi)
  exact (path.frame _ (fun x => safe (c.writable _ x))).trans (h.sha i hi)

#print axioms Path.frame
#print axioms Path.platform
#print axioms Path.df
#print axioms Placed.keep
#print axioms Placed.run
#print axioms Loaded.keep

end Crypto.BlsXmd.X86_64
