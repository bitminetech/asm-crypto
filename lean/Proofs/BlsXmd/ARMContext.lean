import Proofs.BlsXmd.ARMInvoke
import Proofs.BlsXmd.ARMSchedule

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 790000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_sp view_live view_pc view_mem view_scoped code_view)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (Replay localInstruction checkStraightLine_permitted)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion)
open Crypto.Kzg.Challenge.ARM64 (linked_readable)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

def Image.fast : Image → Bool
  | .linuxShaProbe | .linuxShaRunner | .windowsShaProbe | .windowsShaRunner | .macosShaProbe => true
  | _ => false

inductive Part where
  | worker | hash | wrapper

def text (image : Image) (base : Address) : Part → Program
  | .worker => programAt (routine image) base
  | .hash => hashCode image.fast (shaBase image base)
  | .wrapper => programAt outer (base+4320)

structure Code (sc : BorrowScope) (p : Program) : Prop where
  held : ∀ i < p.code.length, sc.protected (addr p.base i)
  safe : ∀ i < p.code.length, ¬sc.exclusive (addr p.base i)

structure Context where
  image : Image
  base : Address
  sc : BorrowScope
  worker : Code sc (text image base .worker)
  hash : Code sc (text image base .hash)

abbrev Context.code (c : Context) := text c.image c.base
abbrev Context.sha (c : Context) := shaBase c.image c.base
noncomputable abbrev Context.cpu (c : Context) := view c.sc
abbrev Context.Path (c : Context) := Crypto.BlsXmd.ARM64.Path c.code c.sc c.image.fast c.sha
abbrev Context.Local (c : Context) := LinkedExecution c.code

structure ReadyCode (c : Context) (s : CPU) : Prop where
  worker : (c.code .worker).CodeLoaded s.mem
  hash : (c.code .hash).CodeLoaded s.mem

variable {c : Context} {s t : CPU} {events : List InstructionObservation}

theorem ReadyCode.worker_view (h : ReadyCode c s) :
    (programAt (routine c.image) c.base).CodeLoaded (c.cpu s).mem :=
  code_view h.worker c.worker.held

theorem ReadyCode.hash_view (h : ReadyCode c s) :
    (hashCode c.image.fast c.sha).CodeLoaded (c.cpu s).mem :=
  code_view h.hash c.hash.held

theorem Code.keep {p : Program} (h : Code c.sc p) (path : c.Path s events t)
    (loaded : p.CodeLoaded s.mem) : p.CodeLoaded t.mem := by
  obtain ⟨aligned,fits,bytes⟩ := codeLoaded_iff.mp loaded
  apply codeLoaded_iff.mpr
  refine ⟨aligned,fits,?_⟩
  intro i hi
  have same := path.frame _ (h.safe i hi)
  unfold addr at same
  simpa only [Arm64.Memory.read8,Arm64.Memory.perm,Arm64.Memory.isLazyFree,same] using bytes i hi

theorem ReadyCode.keep (h : ReadyCode c s) (path : c.Path s events t) : ReadyCode c t :=
  ⟨c.worker.keep path h.worker,c.hash.keep path h.hash⟩

theorem Access.linked (h : Access c.sc s.mem) (path : c.Local s events t) :
    Access c.sc t.mem := by
  refine ⟨fun p held => linked_readable path p 1 (h.read p held),?_⟩
  intro p held
  have w := h.write p held
  simp only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Bool.and_true] at w ⊢
  exact (path.keeps_permissions p) ▸ w

theorem local_path (c : Context) {code : List Instr}
    (path : Replay (programAt (routine c.image) c.base) s code events t)
    (allowed : code.all localInstruction = true) : c.Local s events t :=
  worker_link (worker := Part.worker) rfl path allowed

theorem Context.fragment (c : Context) {off : Nat} {code : List Instr}
    (exactCode : fragmentAt c.image off code = true)
    (pc : s.pc = addr c.base off) (loaded : (c.code .worker).CodeLoaded s.mem)
    (live : t.status = .Running) (step : runDecoded code s = t)
    (trace : decodedEvents code s = events) :
    c.Local s events t := by
  have replay := Crypto.BlsXmd.ARM64.fragment exactCode pc loaded (by rw [step];exact live)
  rw [step,trace] at replay
  exact local_path c replay (checkStraightLine_permitted exactCode)

theorem Context.lift (c : Context) (run : c.Local (c.cpu s) events t) :
    ∃ out, c.Path s events out ∧ t = c.cpu out :=
  lift_linked _ _ run

theorem Context.invoke (c : Context) {site : HashSite} {w : Region} {a : ByteArray}
    (h : Prepared c.sc c.image.fast c.image c.base (c.cpu s) site w a)
    (loaded : ReadyCode c s) :
    ∃ out events, c.Path s events out ∧ Called c.sc c.image.fast c.image c.base s out site a events :=
  h.invoke (text := c.code) (worker := Part.worker) (child := Part.hash) rfl rfl loaded.worker_view
    loaded.hash_view loaded.hash

#print axioms ReadyCode.worker_view
#print axioms ReadyCode.hash_view
#print axioms Code.keep
#print axioms ReadyCode.keep
#print axioms Access.linked
#print axioms local_path
#print axioms Context.fragment
#print axioms Context.lift
#print axioms Context.invoke

end Crypto.BlsXmd.ARM64
