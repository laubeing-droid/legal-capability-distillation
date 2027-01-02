import Std
namespace PageManifest176

structure Page where
  document : Nat
  page : Nat
  physicalRoot : Nat
  digest : Nat
deriving DecidableEq

abbrev Key := Nat × Nat
def keyOf (p : Page) : Key := (p.document,p.page)

def attachmentOK (ps : List Page) (es : List (Key × Key)) : Bool :=
  es.all (fun e => decide (e.1 ∈ ps.map keyOf ∧ e.2 ∈ ps.map keyOf))

def manifestOK (expected actual : List Page) (attachments : List (Key × Key)) : Bool :=
  decide ((expected.map keyOf).Nodup ∧ actual.Perm expected) &&
    attachmentOK actual attachments

theorem manifest_iff (expected actual : List Page) (attachments : List (Key × Key)) :
    manifestOK expected actual attachments = true ↔
    (expected.map keyOf).Nodup ∧ actual.Perm expected ∧
      ∀ e ∈ attachments, e.1 ∈ actual.map keyOf ∧ e.2 ∈ actual.map keyOf := by
  simp [manifestOK,attachmentOK,List.all_eq_true,and_assoc]

theorem manifest_pages_nodup (expected actual : List Page) (attachments : List (Key × Key))
    (h : manifestOK expected actual attachments = true) :
    (actual.map keyOf).Nodup := by
  obtain ⟨nd,perm,_⟩ := (manifest_iff expected actual attachments).mp h
  exact (perm.map keyOf).nodup_iff.mpr nd

theorem no_missing_or_altered_page (expected actual : List Page) (attachments : List (Key × Key))
    (h : manifestOK expected actual attachments = true) (p : Page) :
    p ∈ actual ↔ p ∈ expected :=
  ((manifest_iff expected actual attachments).mp h).2.1.mem_iff

def distinctRoots (ps : List Page) : List Nat := (ps.map Page.physicalRoot).eraseDups

theorem distinct_root_member (ps : List Page) (r : Nat) :
    r ∈ distinctRoots ps ↔ ∃ p ∈ ps, p.physicalRoot = r := by
  simp [distinctRoots,List.mem_map]

def page1 : Page := ⟨5,1,8,100⟩
def page2 : Page := ⟨5,2,8,200⟩

theorem page_multiplicity_and_wrong_digest_counterexamples :
    manifestOK [page1,page2] [page1,page2] [((5,1),(5,2))] = true ∧
    manifestOK [page1,page2] [page1,page1,page2] [] = false ∧
    manifestOK [page1,page2] [page1,⟨5,2,8,999⟩] [] = false ∧
    manifestOK [page1,page2] [page1,page2] [((5,1),(5,3))] = false := by decide

theorem copy_does_not_add_root :
    distinctRoots [page1,page2,⟨6,1,8,100⟩,⟨7,1,8,100⟩] = [8] ∧
    (distinctRoots [page1,page2,⟨6,1,9,100⟩]).length = 2 := by decide

def manifestWithRefs (expected actual : List Page) (expectedRefs actualRefs : List (Key × Key)) : Bool :=
  manifestOK expected actual actualRefs && decide (actualRefs.Perm expectedRefs)

theorem attachment_complete (expected actual : List Page) (expectedRefs actualRefs : List (Key × Key))
    (h : manifestWithRefs expected actual expectedRefs actualRefs = true) (e : Key × Key) :
    e ∈ actualRefs ↔ e ∈ expectedRefs := by
  simp only [manifestWithRefs,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.2.mem_iff

theorem missing_attachment_rejected :
    manifestWithRefs [page1,page2] [page1,page2] [((5,1),(5,2))] [] = false := by decide
end PageManifest176
