       TEMPLATE QUEUE.
      *> A first-in first-out ring of :T: records.
       DEFAULT :CAPACITY: 100.
       01 :NAME:.
          05 :NAME:-SIZE  PIC 9(8) COMP-5 VALUE 0.
             88 :NAME:-EMPTY VALUE 0.
          05 :NAME:-HEAD  PIC 9(8) COMP-5 VALUE 1.
          05 :NAME:-TAIL  PIC 9(8) COMP-5 VALUE 1.
          05 :NAME:-SLOT OCCURS :CAPACITY:.
             10 :NAME:-ITEM LIKE :T:.
       PROCEDURE.
       :NAME:-ADD.
           IF :NAME:-SIZE >= :CAPACITY:
               DISPLAY "panic: add to a full queue" UPON SYSERR
               MOVE 2 TO RETURN-CODE
               STOP RUN
           END-IF
           MOVE :T: TO :NAME:-ITEM (:NAME:-TAIL)
           ADD 1 TO :NAME:-SIZE
           ADD 1 TO :NAME:-TAIL
           IF :NAME:-TAIL > :CAPACITY: MOVE 1 TO :NAME:-TAIL END-IF.
       :NAME:-TAKE.
           IF :NAME:-EMPTY
               DISPLAY "panic: take from an empty queue" UPON SYSERR
               MOVE 2 TO RETURN-CODE
               STOP RUN
           END-IF
           MOVE :NAME:-ITEM (:NAME:-HEAD) TO :T:
           SUBTRACT 1 FROM :NAME:-SIZE
           ADD 1 TO :NAME:-HEAD
           IF :NAME:-HEAD > :CAPACITY: MOVE 1 TO :NAME:-HEAD END-IF.
       END TEMPLATE.
